import Grid.WriterRunBook
import Grid.WriterRunCircuit

/-! Scoped control for the two circuit replays. The currently addressed
gate is returned through a bounded callback before its signed record is
fed to the count or print pass. The layout and the receiver's current
words stay live during the local address and gate work. -/
namespace Grid.WriterRun.Circuit
open Grid.TimeCircuit Grid.CircuitRun Grid.Complexity.CookTableau Grid.Complexity.Guard
open Grid.Complexity.Stream Program

def replayProgram {W m : ℕ} (p : Bool) (hm : m+4 < 2^W)
    (fields : List (Word W)) (finish : Program W (Option (Fin m)))
    (gate : Fin m → Program W (Option Record)) : Book.Replay W :=
  fun _ keep use s => save fields <|
    bindOption (save (keep s) (use s (.start,load m 0 0 0 0 0))) (fun s =>
      bindOption (Counter.over keep (fun s j => use s (guardRecord m j)) (show m+2 < 2^W by omega) s) (fun u =>
        bindOption ((save (keep u) finish).thenDo (fun z =>
          match z with
          | none => .done none
          | some j => save (keep u) (use u (finishRecord p j)))) (fun s =>
            Counter.over keep (fun s j => bindOption (gate j) (use s)) (show m < 2^W by omega) s)))

theorem replayProgram_value {W S B T w m : ℕ} (C : LocalModel S B) (body : Word w) (p : Bool)
    (hm : m = gateCount S B T) (hcap : m+4 < 2^w) (hW : m+4 < 2^W)
    (fields : List (Word W)) (finish : Program W (Option (Fin m)))
    (gate : Fin m → Program W (Option Record))
    (hfinish : finish.value = (RegLocal.Circuit.finalReference (S := S) (B := B) (T := T) body (Fin.last (B*S))).map (Fin.cast hm.symm))
    (hgate : ∀ j, (gate j).value = next C body p hm j)
    (hb : body.value = bodySize S B T) (hS : 0 < S) (hB : 0 < B) :
    Book.Replays (replayProgram p hW fields finish gate) (recordsCircuit p (C.circuit T)) := by
  subst m
  intro σ keep use s
  rw [← replays C body p rfl hcap hb hS hB σ (fun u r => (use u r).value) s]
  simp only [replayProgram,replay,value_save,value_then,value_bindOption,Counter.over_replay,over_spec,
    hgate,hfinish,Fin.cast_refl,Option.map_id,Bind.bind]
  apply Option.bind_congr
  intro s' _
  apply Option.bind_congr
  intro u _
  cases RegLocal.Circuit.finalReference body (Fin.last (B*S)) with
  | none => rfl
  | some i => rfl

theorem replayProgram_within {W m : ℕ} (p : Bool) (hm : m+4 < 2^W)
    (fields : List (Word W)) (finish : Program W (Option (Fin m)))
    (gate : Fin m → Program W (Option Record)) (C : ℕ)
    (hf : fields.length ≤ 12) (hfinish : Within finish (C*W+C))
    (hgate : ∀ j, Within (gate j) (C*W+C)) : Book.Fits (replayProgram p hm fields finish gate) (C+32) := by
  intro σ keep use s k c hk hc
  dsimp only [replayProgram]
  have hK := Nat.zero_le (k*W)
  have hC := Nat.zero_le (C*W)
  apply widen (save_within fields (c := (C+8+k)*W+c+C+1) ?_)
  · have H := Nat.mul_le_mul_right W hf
    simp only [Nat.add_mul,Nat.mul_add,two_mul] at H ⊢
    omega
  apply bindOption_within
  · apply widen (save_within _ (hc _ _))
    have h := Nat.mul_le_mul_right W (hk s)
    simp only [Nat.add_mul, Nat.mul_add,two_mul] at h ⊢
    omega
  · intro u _
    apply bindOption_within
    · apply widen (Counter.over_within _ _ _ u k c hk (by intros; apply hc))
      simp only [Nat.add_mul,Nat.mul_add,two_mul]
      omega
    · intro v _
      apply bindOption_within
      · apply then_within
        · apply widen (save_within _ hfinish)
          have h := Nat.mul_le_mul_right W (hk v)
          simp only [Nat.add_mul,Nat.mul_add,two_mul] at h ⊢
          omega
        · split
          · exact widen (done_within _) (Nat.zero_le _)
          · apply widen (save_within _ (hc _ _))
            have h := Nat.mul_le_mul_right W (hk v)
            simp only [Nat.add_mul,Nat.mul_add,two_mul] at h ⊢
            omega
      · intro t _
        apply widen (Counter.over_within _ _ _ t k (C*W+c+C) hk ?_)
        · simp only [Nat.add_mul,Nat.mul_add,two_mul]
          omega
        · intro u j
          apply bindOption_within (widen (hgate j) (by omega))
          intro r _
          exact widen (hc u r) (by omega)

end Grid.WriterRun.Circuit
