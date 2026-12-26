import Grid.WriterRunBook
import Grid.WriterRunGraphALU

/-! Scoped control for the two graph replays. The candidate pair is
computed inside the nested counted loops. The caller retains the
current row counter, the layout and the outer vertex during an edge
query, including queries whose answer produces no record. -/
namespace Grid.WriterRun.Graph
open Grid.LogGraph Grid.LogGraph.Run Grid.LogGraph.Tape Grid.Complexity.Stream Program
variable {states alphabet : ℕ}

def replayProgram {W : ℕ} (M : Machine states alphabet) (x : List Bool)
    (L : Layout M x.length) (hW : wordBits M x.length ≤ W)
    (start : Program W ℕ) (edge : Fin (vertexCount M x.length) → Fin (vertexCount M x.length) → Program W Bool) :
    Book.Replay W :=
  fun _ keep use s =>
  let fields := L.words.map (fun v => RegLocal.word W v.val)
  let v := L.vertices.val.val
  let hv : vertexCount M x.length < 2^W := (vertex_fit M x.length).trans_le (Nat.pow_le_pow_right (by decide) hW)
  let hg : vertexCount M x.length+2 < 2^W :=
    (scalar_fit M x.length _ (by simp)).trans_le (Nat.pow_le_pow_right (by decide) hW)
  save fields <| bindOption (save (keep s) (use s (.start,load v 0 0 0 0 0))) (fun s =>
    bindOption (Counter.over keep (fun u i => use u (.guard,load v 0 i.val 0 0 0)) hg s) (fun u =>
      (save (keep u) start).thenDo (fun a =>
        bindOption (save (keep u) (use u (.ends,load v 0 0 a 0 0))) (fun s =>
          Counter.over keep (fun s a => Counter.over keep (fun s b =>
            (save [RegLocal.word W a.val,RegLocal.word W b.val] (edge a b)).thenDo (fun yes =>
              if yes then use s (.graph,load v 0 0 a.val b.val 0) else .done (some s))) hv s) hv s))))

theorem replayProgram_value {W : ℕ} (M : Machine states alphabet) (x : List Bool)
    (L : Layout M x.length) (hW : wordBits M x.length ≤ W)
    (start : Program W ℕ) (edge : Fin (vertexCount M x.length) → Fin (vertexCount M x.length) → Program W Bool)
    (hstart : start.value = (firstWord M x.length L).val.val)
    (hedge : ∀ a b, (edge a b).value = RegLocal.Graph.check M x L a b) :
    Book.Replays (replayProgram M x L hW start edge) (signedRecords M x.get) := by
  intro σ keep use s
  rw [← replays M x L σ (fun u r => (use u r).value) s]
  simp only [replayProgram, value_save, value_bindOption, Counter.over_replay, over_spec,
    value_then,hstart,hedge,replay,next,Bind.bind]
  apply Option.bind_congr
  intro a _
  apply Option.bind_congr
  intro b _
  apply Option.bind_congr
  intro c _
  congr 1
  funext u i
  congr 1
  funext t j
  split <;> rfl

theorem replayProgram_within {W : ℕ} (M : Machine states alphabet) (x : List Bool)
    (L : Layout M x.length) (hW : wordBits M x.length ≤ W)
    (start : Program W ℕ) (edge : Fin (vertexCount M x.length) → Fin (vertexCount M x.length) → Program W Bool)
    (C : ℕ) (hs : Within start (C*W+C)) (he : ∀ a b, Within (edge a b) (C*W+C)) :
    Book.Fits (replayProgram M x L hW start edge) (C+32) := by
  intro σ keep use s k c hk hc
  dsimp only [replayProgram]
  have hK := Nat.zero_le (k*W)
  have hC := Nat.zero_le (C*W)
  apply widen (save_within _ (c := (C+18+2*k)*W+c+C+2) ?_)
  · simp only [List.length_map, Layout.words_length,Nat.add_mul]
    omega
  apply bindOption_within
  · apply widen (save_within _ (hc _ _))
    have h := Nat.mul_le_mul_right W (hk s)
    simp only [Nat.add_mul, Nat.mul_add,two_mul] at h ⊢
    omega
  · intro a _
    apply bindOption_within
    · apply widen (Counter.over_within _ _ _ a k c hk (by intros; apply hc))
      simp only [Nat.add_mul,Nat.mul_add,two_mul]
      omega
    · intro u _
      apply then_within
      · apply widen (save_within _ hs)
        have h := Nat.mul_le_mul_right W (hk u)
        simp only [Nat.add_mul,Nat.mul_add,two_mul] at h ⊢
        omega
      · apply bindOption_within
        · apply widen (save_within _ (hc _ _))
          have h := Nat.mul_le_mul_right W (hk u)
          simp only [Nat.add_mul,Nat.mul_add,two_mul] at h ⊢
          omega
        · intro t _
          apply widen (Counter.over_within _ _ _ t k ((C+k+9)*W+c+C+1) hk ?_)
          · simp only [Nat.add_mul,Nat.mul_add,two_mul]
            omega
          · intro s a
            apply widen (Counter.over_within _ _ _ s k ((C+2)*W+c+C) hk ?_)
            · simp only [Nat.add_mul]
              omega
            · intro s b
              apply then_within
              · apply widen (save_within _ (he a b))
                simp only [List.length_cons,List.length_nil,Nat.add_mul]
                omega
              · split
                · apply widen (hc _ _)
                  simp only [Nat.add_mul]
                  omega
                · exact widen (done_within _) (Nat.zero_le _)

end Grid.WriterRun.Graph
