import PowerDigits
import WordGreatest
import MatrixMembership

namespace Andreev.Bit

open DG285 DG285.Plane Andreev.Network

theorem WordTime.strictTest {I : Type*} {A : Type} [Fintype A] {x : I → List A}
    {q d : I → ℕ}
    (order : WordTime x (fun t => marks (q t)))
    (candidate : WordTime x (fun t => marks (d t))) :
    WordTime x (fun t => [decide (strictCap (q t) (d t))]) := by
  have square := candidate.mul candidate
  have e := (WordTime.fixed x (marks 4)).mul square
  have h := order.powerBelow e order
  refine h.congr (fun _ => rfl) ?_
  intro t
  change [decide (q t ^ (4 * (d t * d t)) < 2 ^ q t)] = [decide (q t ^ (4 * d t ^ 2) < 2 ^ q t)]
  simp only [pow_two]

/-- The published strict cutoff, including its values at the two
small arguments which cannot be field orders. -/
theorem johnson_time : WordTime marks (fun q => marks (johnson q)) := by
  apply WordTime.greatest strictCap (WordTime.self marks)
  let J := (q : ℕ) × Fin (q+1)
  let env (t : J) := marks t.1
  let pos (t : J) := marks t.2.val
  exact (WordTime.fst env pos).strictTest (WordTime.snd env pos)

theorem johnson_membership (u : FieldScope) (nz : Bool) :
    InNP (matrixExists u nz johnson) ∧ InSharpP (matrixCount u nz johnson) := by
  apply matrix_membership u nz johnson_time
  intro q hq
  have := (johnson_range q hq).2
  omega

theorem johnson_prime_setup {I : Type*} {A : Type} [Fintype A] {x : I → List A} {s : I → ℕ}
    (size : WordTime x (fun i => marks (s i))) (hs : ∀ i, 2 ≤ s i) :
    WordTime x (fun i => (primeAbove (target 2 (s i))).word johnson) :=
  WordTime.primeSetup 2 size hs johnson_time

theorem johnson_power_setup (p : ℕ) [Fact p.Prime] {I : Type*} {A : Type} [Fintype A]
    {x : I → List A} {s : I → ℕ}
    (size : WordTime x (fun i => marks (s i))) (hs : ∀ i, 2 ≤ s i) :
    WordTime x (fun i =>
      (powerAbove p (target 2 (s i)) (target_bounds 2 (hs i)).2.1).word johnson) :=
  WordTime.powerSetup p 2 size hs johnson_time

theorem johnson_strict_boundary :
    16 ^ (4 * 1^2) = (2:ℕ) ^ 16 ∧ johnson 16 = 0 ∧ johnson 17 = 1 ∧
      johnson 0 = 0 ∧ johnson 1 = 1 := by decide

#print axioms johnson_strict_boundary
#print axioms WordTime.strictTest
#print axioms johnson_time
#print axioms johnson_membership
#print axioms johnson_prime_setup
#print axioms johnson_power_setup

end Andreev.Bit
