import PresentedReadout
import WordPower

namespace Andreev.Bit

open Polynomial DG285.Membership DG285.Membership.FieldInput

universe u

variable {I : Type u} {A : Type} [Fintype A]
  {x : I → List A} {p d : I → ℕ} [∀ t, Fact (p t).Prime]
  {f : ∀ t, Polynomial (ZMod (p t))}

/-- Construct the monic candidate indexed by its lower coefficient digits. -/
theorem PolyCost.candidate (a : ∀ t, Fin (p t ^ d t))
    (base : WordTime x (fun t => marks (p t)))
    (degree : WordTime x (fun t => marks (d t)))
    (order : WordTime x (fun t => marks (p t ^ d t)))
    (num : WordTime x (fun t => marks (a t).val)) :
    PolyCost x (fun t => monicFromDigits (FieldInput.digits (p t) (d t) (a t))) := by
  letI : ∀ t, NeZero (p t) := fun t => ⟨(Fact.out : (p t).Prime).ne_zero⟩
  have leading : PolyCost x (fun t => (X : Polynomial (ZMod (p t))) ^ d t) := by
    intro J B _ y r j input idx
    have test := idx.equal (input.trans (degree.reindex r))
    refine (test.cond (WordTime.fixed y (marks 1)) (WordTime.fixed y (marks 0))).congr
      (fun _ => rfl) ?_
    intro s
    haveI : Fact (1 < p (r s)) := ⟨(Fact.out : (p (r s)).Prime).one_lt⟩
    rw [coeff_X_pow]
    by_cases h : j s = d (r s) <;> simp [h, ZMod.val_one, ZMod.val_zero]
  exact leading.add (PolyCost.rep a base degree order num) base

private noncomputable def passes {p : ℕ} [Fact p.Prime] (f : Polynomial (ZMod p))
    (d : ℕ) (a : Fin (p ^ d)) : Bool :=
  decide (f %ₘ monicFromDigits (FieldInput.digits p d a) ≠ 0)

/-- Test every monic candidate of the indicated degree. -/
private theorem trialDegree (hf : PolyCost x f) (bound : ∀ t, d t ≤ (f t).natDegree)
    (base : WordTime x (fun t => marks (p t)))
    (degree : WordTime x (fun t => marks (f t).natDegree))
    (order : WordTime x (fun t => marks (Q (f t))))
    (dTime : WordTime x (fun t => marks (d t))) :
    WordTime x (fun t => [(List.finRange (p t ^ d t)).all (passes (f t) (d t))]) := by
  obtain ⟨poly, hpoly⟩ := order.size
  have count : WordTime x (fun t => marks (p t ^ d t)) :=
    WordTime.powBounded poly base dTime (fun t => (Fact.out : (p t).Prime).pos)
      (fun t => (Nat.pow_le_pow_right (Fact.out : (p t).Prime).pos (bound t)).trans
        (by simpa only [marks_length] using hpoly t))
  let J := (t : I) × Fin (p t ^ d t)
  let r (a : J) := a.1
  let old (a : J) := x (r a)
  let pos (a : J) := marks a.2.val
  let input (a : J) := wordPair (old a) (pos a)
  letI : ∀ a : J, Fact (p (r a)).Prime := fun a => inferInstanceAs (Fact (p a.1).Prime)
  let g (a : J) := monicFromDigits (FieldInput.digits (p (r a)) (d (r a)) a.2)
  have monic (a : J) : (g a).Monic := monicFromDigits_monic _
  have dg (a : J) : (g a).natDegree = d (r a) := monicFromDigits_degree _
  have data := WordTime.fst old pos
  have baseJ := data.trans (base.reindex r)
  have dJ := data.trans (dTime.reindex r)
  have countJ := data.trans (count.reindex r)
  have hg : PolyCost input g :=
    PolyCost.candidate (fun a : J => a.2) baseJ dJ countJ (WordTime.snd old pos)
  have degreeJ := data.trans (degree.reindex r)
  have orderJ := data.trans (order.reindex r)
  have boundJ := degreeJ.add (WordTime.fixed input (marks 1))
  have space : WordTime input (fun a => marks (p (r a) ^ ((f (r a)).natDegree + 1))) := by
    refine (orderJ.mul baseJ).congr (fun _ => rfl) ?_
    intro a
    rw [Q, pow_succ]
  let zero (a : J) : Fin (Q (g a)) := (index (g a) (monic a)).symm 0
  have zeroTime : WordTime input (fun a => marks (zero a).val) :=
    (WordTime.fixed input (marks 0)).congr (fun _ => rfl)
      (fun a => congrArg marks (index_zero (g a) (monic a)).symm)
  have check := PolyCost.testResidue (p := fun a : J => p (r a))
    (m := fun a => (f (r a)).natDegree + 1) zero hg (hf.reindex r data)
    (fun _ => Nat.lt_succ_self _) baseJ
    (dJ.congr (fun _ => rfl) (fun a => congrArg marks (dg a).symm))
    (countJ.congr (fun _ => rfl) (fun a => by rw [Q, dg a]))
    boundJ space zeroTime monic
  refine WordTime.allFin (fun t => passes (f t) (d t)) count ?_
  refine (check.trans (WordTime.symbol _ (fun b => [!b]))).congr (fun _ => rfl) ?_
  intro a
  change [!decide (residueIndex (g a) (f (r a)) = zero a)] =
    [decide (f (r a) %ₘ g a ≠ 0)]
  have eqZero : residueIndex (g a) (f (r a)) = zero a ↔ f (r a) %ₘ g a = 0 := by
    rw [residueIndex_eq _ (monic a)]
    change (index (g a) (monic a)).symm (AdjoinRoot.mk (g a) (f (r a))) =
      (index (g a) (monic a)).symm 0 ↔ f (r a) %ₘ g a = 0
    rw [Equiv.apply_eq_iff_eq, AdjoinRoot.mk_eq_zero, modByMonic_eq_zero_iff_dvd (monic a)]
  by_cases h : f (r a) %ₘ g a = 0
  · simp [h, eqZero.mpr h]
  · simp [h, mt eqZero.mp h]

/-- Run the finite trial-irreducibility test with a uniform polynomial-time
machine when the base, degree and field order are available in unary. -/
theorem PolyCost.trial (hf : PolyCost x f)
    (base : WordTime x (fun t => marks (p t)))
    (degree : WordTime x (fun t => marks (f t).natDegree))
    (order : WordTime x (fun t => marks (Q (f t)))) :
    WordTime x (fun t => [trialIrreducible (f t)]) := by
  let n (t : I) := (f t).natDegree / 2
  have count : WordTime x (fun t => marks (n t)) :=
    degree.div (WordTime.fixed x (marks 2))
  let J := (t : I) × Fin (n t)
  let r (a : J) := a.1
  let old (a : J) := x (r a)
  let pos (a : J) := marks a.2.val
  let input (a : J) := wordPair (old a) (pos a)
  let d (a : J) := a.2.val + 1
  letI : ∀ a : J, Fact (p (r a)).Prime := fun a => inferInstanceAs (Fact (p a.1).Prime)
  have data := WordTime.fst old pos
  have dTime : WordTime input (fun a => marks (d a)) :=
    (WordTime.snd old pos).add (WordTime.fixed input (marks 1))
  have bound (a : J) : d a ≤ (f (r a)).natDegree :=
    (Nat.succ_le_of_lt a.2.isLt).trans (Nat.div_le_self _ _)
  have inner := trialDegree (hf.reindex r data) bound (data.trans (base.reindex r))
    (data.trans (degree.reindex r)) (data.trans (order.reindex r)) dTime
  have both := WordTime.allFin (fun t i =>
    (List.finRange (p t ^ (i.val + 1))).all (passes (f t) (i.val + 1))) count inner
  have isZero := degree.equal (WordTime.fixed x (marks 0))
  refine (isZero.cond (WordTime.fixed x [false]) both).congr (fun _ => rfl) ?_
  intro t
  by_cases h : (f t).natDegree = 0
  · simp [trialIrreducible, h]
  · simp [trialIrreducible, n, h]
    apply congrArg (List.all _)
    funext i
    apply congrArg (List.all _)
    funext a
    simp [passes]

#print axioms PolyCost.candidate
#print axioms PolyCost.trial

end Andreev.Bit
