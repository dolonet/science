import WordFirst
import WordArrayBuild
import Modulus

namespace Andreev.Bit

open DG285.Membership.FieldInput
open DG29.Presentation (candidate)

variable {I : Type*} {A : Type} [Fintype A]
  {x : I → List A} {p d : I → ℕ} [∀ t, Fact (p t).Prime]

/-- Search the monic candidates in index order and write the first hit in unary. -/
theorem WordTime.firstIndex
    (base : WordTime x (fun t => marks (p t)))
    (degree : WordTime x (fun t => marks (d t)))
    (order : WordTime x (fun t => marks (p t ^ d t)))
    (hd : ∀ t, d t ≠ 0) : WordTime x (fun t => marks (DG29.Presentation.firstIndex (p t) (d t)).val) := by
  let J := (t : I) × Fin (p t ^ d t)
  let r : J → I := Sigma.fst
  let old (a : J) := x (r a)
  let pos (a : J) := marks a.2.val
  let input (a : J) := wordPair (old a) (pos a)
  letI : ∀ a : J, Fact (p (r a)).Prime := fun a => inferInstanceAs (Fact (p a.1).Prime)
  let g (a : J) := candidate (p (r a)) (d (r a)) a.2
  have data := WordTime.fst old pos
  have baseJ := data.trans (base.reindex r)
  have degreeJ := data.trans (degree.reindex r)
  have orderJ := data.trans (order.reindex r)
  have hg : PolyCost input g :=
    PolyCost.candidate (fun a : J => a.2) baseJ degreeJ orderJ (WordTime.snd old pos)
  have hgdeg (a : J) : (g a).natDegree = d (r a) := monicFromDigits_degree _
  have check := PolyCost.trial hg baseJ
    (degreeJ.congr (fun _ => rfl) (fun a => congrArg marks (hgdeg a).symm))
    (orderJ.congr (fun _ => rfl) (fun a => by rw [Q, hgdeg a]))
  let test (t : I) (i : Fin (p t ^ d t)) := trialIrreducible (candidate (p t) (d t) i)
  refine WordTime.firstFin test order check (fun t => DG29.Presentation.firstIndex (p t) (d t)) ?_
  intro t
  change (List.finRange _).find? (test t) = some (((List.finRange _).find? (test t)).getD _)
  cases h : (List.finRange (p t ^ d t)).find? (test t) with
  | none =>
    obtain ⟨i, hi⟩ := DG29.Presentation.some_candidate (p t) (d t) (hd t)
    exact (List.find?_eq_none.mp h i (List.mem_finRange i) hi).elim
  | some i => rfl

/-- Uniform access to the coefficients of the selected modulus. -/
theorem PolyCost.modulus
    (base : WordTime x (fun t => marks (p t)))
    (degree : WordTime x (fun t => marks (d t)))
    (order : WordTime x (fun t => marks (p t ^ d t)))
    (hd : ∀ t, d t ≠ 0) : PolyCost x (fun t => DG29.Presentation.modulus (p t) (d t)) :=
  PolyCost.candidate (fun t => DG29.Presentation.firstIndex (p t) (d t)) base degree order
    (WordTime.firstIndex base degree order hd)

/-- Write the fixed-width array of coefficients below the leading term. -/
theorem WordTime.modulusArray
    (base : WordTime x (fun t => marks (p t)))
    (degree : WordTime x (fun t => marks (d t)))
    (order : WordTime x (fun t => marks (p t ^ d t)))
    (hd : ∀ t, d t ≠ 0) :
    WordTime x (fun t => numericTable (lowerArray (DG29.Presentation.modulus (p t) (d t)))) := by
  let f (t : I) := DG29.Presentation.modulus (p t) (d t)
  let J := (t : I) × Fin (f t).natDegree
  let r : J → I := Sigma.fst
  let old (a : J) := x (r a)
  let pos (a : J) := marks a.2.val
  have rows : WordTime x (fun t => marks (f t).natDegree) :=
    degree.congr (fun _ => rfl)
      (fun t => congrArg marks (DG29.Presentation.degree (p t) (d t)).symm)
  exact WordTime.arrayBuild (fun t => lowerArray (f t)) rows base
    ((PolyCost.modulus base degree order hd) J r (fun a => a.2.val)
      (WordTime.fst old pos) (WordTime.snd old pos))

#print axioms WordTime.firstIndex
#print axioms PolyCost.modulus
#print axioms WordTime.modulusArray

end Andreev.Bit
