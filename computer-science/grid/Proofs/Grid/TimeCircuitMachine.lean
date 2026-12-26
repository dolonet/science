import Grid.TimeCircuitLocal
import Grid.TimeCircuitAccept

namespace Grid.TimeCircuit
open Grid.Complexity.CookTableau Grid.Complexity.Guard Grid.Complexity.Stream
variable {q a r : ℕ} {M : Machine q a r}

def alphabetSize (q a : ℕ) := a * (q+1)

def cellIndex (q a : ℕ) : Cell q a ≃ Fin (alphabetSize q a) :=
  (Equiv.prodCongr (Equiv.refl _) (finSuccEquiv q).symm).trans finProdFinEquiv

def Deterministic.bandModel (D : Deterministic M) (input : List (Fin a)) (T : ℕ) :
    LocalModel (alphabetSize q a) (band input.length T) where
  blank := cellIndex q a (offCell (M := M))
  initial p := cellIndex q a (cell (M.initial input) (address input.length T p))
  left p := movedPosition input.length T p .left
  right p := movedPosition input.length T p .right
  update l c r :=
    cellIndex q a (D.localUpdate ((cellIndex q a).symm l) ((cellIndex q a).symm c)
      ((cellIndex q a).symm r))
  accepting c := decide (((cellIndex q a).symm c).2 = some M.accept)

private theorem none_outside {n T : ℕ} {p : Fin (band n T)} {dir : Motion}
    (h : movedPosition n T p dir = none) :
    address n T p + dir.delta < -(T : ℤ) ∨ (n : ℤ) + T < address n T p + dir.delta := by
  by_contra no
  have hlo : -(T : ℤ) ≤ address n T p + dir.delta := by omega
  have hhi : address n T p + dir.delta < (n : ℤ) + T + 1 := by omega
  let v := position n T (address n T p + dir.delta) hlo hhi
  have hh : movedPosition n T p dir = some v :=
    (movedPosition_iff (d := dir)).mpr (address_position ..)
  rw [h] at hh
  contradiction

theorem Deterministic.band_values (D : Deterministic M) (input : List (Fin a)) (T t : ℕ)
    (ht : t ≤ T) (p : Fin (band input.length T)) :
    (D.bandModel input T).values t p =
      cellIndex q a (cell (D.execute input t) (address input.length T p)) := by
  induction t generalizing p with
  | zero => rfl
  | succ t ih =>
    let C := D.bandModel input T
    have old : t ≤ T := by omega
    have neighbor (direction : Motion) :
        actualAt C t (movedPosition input.length T p direction) =
          cellIndex q a (cell (D.execute input t) (address input.length T p + direction.delta)) := by
      cases hmove : movedPosition input.length T p direction with
      | none =>
        have ho := D.outside_band input old (none_outside hmove)
        rw [ho]
        rfl
      | some v =>
        have hv : address input.length T v = address input.length T p + direction.delta :=
          movedPosition_iff.mp hmove
        change C.values t v = _
        rw [ih old, hv]
    change C.update (actualAt C t (movedPosition input.length T p .left))
      (C.values t p) (actualAt C t (movedPosition input.length T p .right)) = _
    rw [neighbor .left, neighbor .right, ih old]
    change cellIndex q a (D.localUpdate
      ((cellIndex q a).symm (cellIndex q a (cell (D.execute input t)
        (address input.length T p + Motion.left.delta))))
      ((cellIndex q a).symm (cellIndex q a (cell (D.execute input t) (address input.length T p))))
      ((cellIndex q a).symm (cellIndex q a (cell (D.execute input t)
        (address input.length T p + Motion.right.delta))))) = _
    simp only [Equiv.symm_apply_apply, Motion.delta, ← sub_eq_add_neg]
    rw [← D.local_step]
    rfl

theorem Deterministic.band_acceptance (D : Deterministic M) (input : List (Fin a)) (T : ℕ) :
    (∃ p, (D.bandModel input T).accepting ((D.bandModel input T).values T p) = true) ↔
      M.acceptsAt input T := by
  rw [D.run_acceptance]
  constructor
  · rintro ⟨p, hp⟩
    rw [D.band_values input T T le_rfl] at hp
    change decide (((cellIndex q a).symm (cellIndex q a (cell (D.execute input T)
      (address input.length T p)))).2 = some M.accept) = true at hp
    rw [Equiv.symm_apply_apply, decide_eq_true_eq] at hp
    unfold cell at hp
    split at hp
    · exact Option.some.inj hp
    · contradiction
  · intro h
    let c := D.execute input T
    obtain ⟨hl, hr⟩ := D.run_head input T
    let p := position input.length T c.head hl (by dsimp only [c]; omega)
    refine ⟨p, ?_⟩
    rw [D.band_values input T T le_rfl]
    change decide (((cellIndex q a).symm (cellIndex q a (cell c
      (address input.length T p)))).2 = some M.accept) = true
    rw [Equiv.symm_apply_apply, address_position]
    simp [cell, c, h]

def Deterministic.realizingCircuit (D : Deterministic M) (input : List (Fin a)) (T : ℕ) :
    Circuit (gateCount (alphabetSize q a) (band input.length T) T) :=
  (D.bandModel input T).circuit T

theorem Deterministic.realizingCircuit_value (D : Deterministic M) (input : List (Fin a)) (T : ℕ) :
    let C := D.realizingCircuit input T
    run C (gateCount (alphabetSize q a) (band input.length T) T) C.out = true ↔
      M.acceptsAt input T :=
  (finite_circuit_value (D.bandModel input T) T).trans (D.band_acceptance input T)

/-- Both polarities of the signed-recognition reduction accept exactly the deterministic computation. -/
theorem deterministic_recognition (D : Deterministic M) (input : List (Fin a)) (T : ℕ) (b : Bool) :
    let m := gateCount (alphabetSize q a) (band input.length T) T
    let C := D.realizingCircuit input T
    realizes (m+3) (if b then 2 else 1) (if b then 1 else 2) 3 (m+4)
      (recordsCircuit b C) (M.acceptsAt input T) := by
  dsimp only
  have h := D.realizingCircuit_value input T
  dsimp only at h
  rw [← h]
  exact circuit_reduction b (D.realizingCircuit input T)

end Grid.TimeCircuit
