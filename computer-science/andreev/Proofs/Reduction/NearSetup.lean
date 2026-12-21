import FieldSelection
import WitnessClasses
import SingleWord

namespace Andreev.Bit

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {a : I → ℕ} {k : ℕ → ℕ}

/-- Write the field presentation and cap at the least power strictly above the threshold. -/
theorem WordTime.nearPower (p : ℕ) [hp : Fact p.Prime]
    (bound : WordTime x (fun i => marks (a i))) (ha : ∀ i, 2 ≤ a i)
    (cap : WordTime marks (fun q => marks (k q))) :
    WordTime x (fun i => (powerAbove p (a i) (ha i)).word k) := by
  have base := WordTime.fixed x (marks p)
  have value := bound.add (WordTime.fixed x (marks 1))
  have ge (i : I) := (ha i).trans (Nat.le_succ _)
  have prime (_ : I) := hp.out.two_le
  exact WordTime.fieldChoice _ base (base.clogBase value prime ge)
    (base.powerOrder value prime ge) cap

/-- Write the field presentation and cap at the least prime strictly above the threshold. -/
theorem WordTime.nearPrime (bound : WordTime x (fun i => marks (a i)))
    (ha : ∀ i, 2 ≤ a i) (cap : WordTime marks (fun q => marks (k q))) :
    WordTime x (fun i => (primeAbove (a i)).word k) := by
  have prime := bound.nextPrime ha
  exact WordTime.fieldChoice _ prime (WordTime.fixed x (marks 1))
    (prime.congr (fun _ => rfl) (by intro i; simp [FieldChoice.q, primeAbove])) cap

#print axioms Andreev.Bit.WordTime.nearPower
#print axioms Andreev.Bit.WordTime.nearPrime

end Andreev.Bit
