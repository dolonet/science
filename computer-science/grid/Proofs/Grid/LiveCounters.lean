import Grid.FetchTargets

/-! The two real turn meters are additional live words. Their bounds
are obtained from prefixes of the actual masked run, before the final
polynomial is applied. -/
namespace Grid.Physical.Live
open Succinct SuccinctCost Scan Wire Dispatch Fetch
open Grid.ScanDigits (encode encode_length decode decode_encode)
variable {d B : ℕ} {n : Fin d → ℤ}
variable {X : Finset (Point (Fin d))} {l : List (Raw (Fin d) B)}
variable {D : Tape X l} {F : Book D} {E : Tape (screen n) l}

theorem accesses_bound (M : ℕ) : accesses M ≤ (M+4)^3 := by
  let X := M+4
  have ha : M*(M+1) ≤ X*X := Nat.mul_le_mul (by dsimp [X]; omega) (by dsimp [X]; omega)
  have hc : 2 ≤ X*X := (by decide : 2 ≤ 4*4).trans
    (Nat.mul_le_mul (by dsimp [X]; omega) (by dsimp [X]; omega))
  have hX : 3 ≤ X := by dsimp [X]; omega
  calc
    accesses M ≤ 3*(X*X) := by unfold accesses; rw [Nat.mul_assoc]; omega
    _ ≤ X*(X*X) := Nat.mul_le_mul_right _ hX
    _ = (M+4)^3 := by dsimp [X]; ring

theorem jobCap_bound (M : ℕ) : jobCap M ≤ (M+4)^3 := by
  have h₂ : (M+4)^2 ≤ (M+4)^3 := Nat.pow_le_pow_right (by omega) (by decide)
  have h₃ : jobCap M ≤ (M+4)^2 := by unfold jobCap; nlinarith
  exact h₃.trans h₂

def meterWidth (M g : ℕ) := (g+4)*bitsPerWord M+(g+1).size

theorem meter_capacity (M g : ℕ) : reloadCap M g < 2 ^ meterWidth M g := by
  let w := bitsPerWord M
  let X := M+4
  have he : X < 2^w := (show X ≤ 4*M+7 by dsimp [X]; omega).trans_lt (Nat.lt_size_self _)
  have h₂ : 2 ≤ 2^w := (show 2 ≤ X by dsimp [X]; omega).trans he.le
  have ha : reloadCap M g ≤ (g+1)*(2*X^(g+3)) := by
    unfold reloadCap steps
    change 2*X^g*((g+1)*accesses M) ≤ _
    rw [pow_add]
    calc
      _ ≤ 2*X^g*((g+1)*X^3) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (accesses_bound M))
      _ = _ := by ring
  have hb : 2*X^(g+3) ≤ (2^w)^(g+4) := calc
    _ ≤ 2^w*(2^w)^(g+3) := Nat.mul_le_mul h₂ (Nat.pow_le_pow_left he.le _)
    _ = _ := (pow_succ' (2^w) (g+3)).symm
  apply (ha.trans (Nat.mul_le_mul_left _ hb)).trans_lt
  change (g+1)*(2^w)^(g+4) < 2^((g+4)*w+(g+1).size)
  calc
    _ < 2^(g+1).size*(2^w)^(g+4) :=
      Nat.mul_lt_mul_of_pos_right (Nat.lt_size_self _) (Nat.pow_pos (Nat.pow_pos (by decide)))
    _ = _ := by rw [← pow_mul,← pow_add]; congr 1; ring

theorem reads_at (P : Port F) (f : Action (Op X l)) (q : Node X l) (s : List Bool)
    (g t : ℕ) (hg : (code P q).height ≤ g) (ht : t ≤ steps P.bits.length g) :
    (turns P f q t (.enter [],s) 0).reads ≤ reloadCap P.bits.length g := by
  have hB := P.valid.symm ▸ BookTape.bookTape_bound F
  have hp := (weight_bound _ hg).trans
    (Nat.pow_le_pow_left (Nat.add_le_add_right hB 4) g)
  obtain ⟨_,hd⟩ := Dispatch.machine f (code P q) g ((P.bits.length+4)^g) hg hp s
  have hr := (turns_spec P f q t (.enter [],s) 0 hd).2
  have ha : accesses B ≤ accesses P.bits.length := by unfold accesses; gcongr
  unfold reloadCap
  rw [zero_add] at hr
  exact hr.trans (Nat.mul_le_mul ht (Nat.mul_le_mul_left _ ha))

def outerReads (P : Port F) (b : Engine) (p : Program) (s : List Bool) (t : ℕ) :=
  (turns P (act P b) (root D b p) t (.enter [],s) 0).reads

def innerReads (P : Port F) (r : State X l) (f : Family) (a : Job X) (u : ℕ) :=
  (turns P (operation P .plain) (command D r f a) u (.enter [],[]) 0).reads

theorem outerReads_fit (P : Port F) (b : Engine) (p : Program) (s : List Bool)
    (t : ℕ) (ht : t ≤ steps P.bits.length (rank p)) :
    outerReads P b p s t < 2 ^ meterWidth P.bits.length (rank p) := by
  have h : (code P (root D b p)).height ≤ rank p := by
    rw [root,gen_code]
    exact compile_height _ _ _ _
  exact (reads_at P _ _ s _ _ h ht).trans_lt (meter_capacity ..)

theorem innerReads_fit (P : Port F) (r : State X l) (f : Family) (a : Job X)
    (u : ℕ) (hu : u ≤ steps P.bits.length 38) :
    innerReads P r f a u < 2 ^ meterWidth P.bits.length 38 := by
  have h : (code P (command D r f a)).height ≤ 38 := by
    rw [command_code]
    exact (lower_cost _).2.trans ((live_le _).trans (grade_bound a))
  exact (reads_at P _ _ [] _ _ h hu).trans_lt (meter_capacity ..)

/-- Both real meter fields can be saved at the same time and recovered
from their reserved words. The proof uses the values in the running
turn machines. -/
theorem live_turn_meters (P : Port F) (b : Engine) (p : Program) (s : List Bool) (t : ℕ)
    (r : State X l) (f : Family) (a : Job X) (u : ℕ)
    (ht : t ≤ steps P.bits.length (rank p)) (hu : u ≤ steps P.bits.length 38) :
    let M := P.bits.length
    let out := encode (meterWidth M (rank p)) (outerReads P b p s t)
    let inn := encode (meterWidth M 38) (innerReads P r f a u)
    (out++inn).length = meterWidth M (rank p)+meterWidth M 38 ∧
      decode out = outerReads P b p s t ∧ decode inn = innerReads P r f a u := by
  refine ⟨by simp,decode_encode (outerReads_fit P b p s t ht),decode_encode (innerReads_fit P r f a u hu)⟩

end Grid.Physical.Live
