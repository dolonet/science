import ProgramCostLists
import RawCircuit

namespace Andreev.Cost

open Andreev.Network DG285.ProgramCost

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]
  {S : Finset K} {s k n : ℕ} {T : Table S s}

def padded (hn : n ≤ s) (p : Input n → Prop) (x : Input s) : Prop :=
  p (fun j => x (Fin.castLE hn j)) ∧ ∀ j, n ≤ j.val → x j = false

/-- Only the realization condition of universality is needed for counting. -/
def Universal (T : Table S s) (k : ℕ) : Prop :=
  ∀ {n g : ℕ} (C : RawCircuit n g) (_ : g ≤ s) (hn : n ≤ s),
    ∃ u, ∀ x, Accepts T k u x ↔ padded hn C.accepted x

theorem padded_injective (hn : n ≤ s) : Function.Injective (padded hn) := by
  intro p r h
  funext x
  let y : Input s := fun j => if hj : j.val < n then x ⟨j.val, hj⟩ else false
  have pre : (fun j => y (Fin.castLE hn j)) = x := by
    funext j
    simp [y, j.isLt]
  have tail : ∀ j, n ≤ j.val → y j = false := by
    intro j hj
    simp [y, Nat.not_lt.mpr hj]
  have hy := congrFun h y
  unfold padded at hy
  rw [pre, and_iff_left tail, and_iff_left tail] at hy
  exact hy

theorem realize_family (hu : Universal T k) (hn : n ≤ s) {J : Type*}
    (p : J → Input n → Prop) (hinj : Function.Injective p)
    (zero : ∀ j, p j (fun _ => false))
    (small : ∀ j, ∃ g ≤ s, ∃ C : RawCircuit n g, ∀ x, C.accepted x ↔ p j x) :
    Nonempty (Family T k J) := by
  have cond : ∀ j, ∃ u, ∀ x, Accepts T k u x ↔ padded hn (p j) x := by
    intro j
    obtain ⟨g, hg, C, hc⟩ := small j
    rw [show p j = C.accepted from (funext fun x => propext (hc x)).symm]
    exact hu C hg hn
  choose u hu' using cond
  exact ⟨⟨⟨fun j => padded hn (p j), (padded_injective hn).comp hinj⟩, u, hu',
    fun _ => false, fun j => ⟨zero j, fun _ _ => rfl⟩⟩⟩

#print axioms padded_injective
#print axioms realize_family

end Andreev.Cost
