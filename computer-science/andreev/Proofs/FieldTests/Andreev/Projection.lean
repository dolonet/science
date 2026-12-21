import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card

/-!
# From a locally readable representation to a projection

The construction of a representation is an input to this module. The types of
rows, letters, words, and coordinates are independent of the weight semiring.
-/

open scoped BigOperators

namespace Andreev.Projection

variable {Row Col Word Index Letter R S : Type*}

/-- Every word specifies one cell per row. -/
structure Table (Row Col Word : Type*) where
  value : Word → Row → Col
  marked : Row → Col → Prop

def Table.Contains (table : Table Row Col Word) (word : Word) : Prop :=
  ∀ row, table.marked row (table.value word row)

/-- The input promised by the representation theorem, with a general finite
alphabet in place of the two bit values. -/
structure Representation (Row Col Word Index Letter : Type*)
    extends Table Row Col Word where
  address : Index ↪ Row
  read : Index → Col → Letter
  accepts : (Index → Letter) → Prop
  equiv : {word : Word // toTable.Contains word} ≃ {input // accepts input}
  read_eq (word : {word : Word // toTable.Contains word}) (i : Index) :
    read i (value word.val (address i)) = (equiv word).val i

namespace Table

variable (table : Table Row Col Word)

/-- The graph monomial of a fixed word, evaluated at supplied cell weights. -/
def wordWeight [Fintype Row] [CommMonoid R] (cell : Row → Col → R) (word : Word) : R :=
  ∏ row, cell row (table.value word row)

/-- The sum of graph monomials over the entire supplied word type. -/
def graphSum [Fintype Row] [Fintype Word] [CommSemiring R] (cell : Row → Col → R) : R :=
  ∑ word, table.wordWeight cell word

/-- The source polynomial has a separate variable for every cell. -/
noncomputable def graphPolynomial [Fintype Row] [Fintype Word] (R : Type*) [CommSemiring R] :
    MvPolynomial (Row × Col) R :=
  table.graphSum (fun row col => MvPolynomial.X (row, col))

end Table

namespace Representation

variable (rep : Representation Row Col Word Index Letter)

/-- Assign zero to unmarked cells, the decoded weight at a distinguished row,
and one to every other marked cell. -/
noncomputable def cellWeight [Zero R] [One R] (weight : Index → Letter → R)
    (row : Row) (col : Col) : R := by
  classical
  exact if rep.marked row col then
    if h : ∃ i, rep.address i = row then
      weight (Classical.choose h) (rep.read (Classical.choose h) col)
    else 1
  else 0

@[simp] theorem cellWeight_unmarked [Zero R] [One R] (weight : Index → Letter → R)
    {row : Row} {col : Col} (h : ¬ rep.marked row col) :
    rep.cellWeight weight row col = 0 := by
  classical
  simp [cellWeight, h]

@[simp] theorem cellWeight_marked_address [Zero R] [One R] (weight : Index → Letter → R)
    (i : Index) {col : Col} (h : rep.marked (rep.address i) col) :
    rep.cellWeight weight (rep.address i) col = weight i (rep.read i col) := by
  classical
  have hi : ∃ j, rep.address j = rep.address i := ⟨i, rfl⟩
  have hc : Classical.choose hi = i := rep.address.injective (Classical.choose_spec hi)
  rw [cellWeight, if_pos h, dif_pos hi, hc]

@[simp] theorem cellWeight_marked_other [Zero R] [One R] (weight : Index → Letter → R)
    {row : Row} {col : Col} (h : rep.marked row col)
    (hr : ¬ ∃ i, rep.address i = row) :
    rep.cellWeight weight row col = 1 := by
  classical
  simp [cellWeight, h, hr]

/-- Every word outside the containment condition has a zero factor. -/
theorem wordWeight_of_not_contains [Fintype Row] [CommMonoidWithZero R]
    (weight : Index → Letter → R) {word : Word} (h : ¬ rep.toTable.Contains word) :
    rep.toTable.wordWeight (rep.cellWeight weight) word = 0 := by
  classical
  have hrow : ∃ row, ¬ rep.marked row (rep.value word row) := by
    by_contra hn
    exact h (fun row => by_contra (fun hm => hn ⟨row, hm⟩))
  obtain ⟨row, hm⟩ := hrow
  exact Finset.prod_eq_zero (Finset.mem_univ row) (rep.cellWeight_unmarked weight hm)

/-- A contained word contributes one factor for each input coordinate,
with the label prescribed by the representation. -/
theorem wordWeight_of_contains [Fintype Row] [Fintype Index] [CommMonoidWithZero R]
    (weight : Index → Letter → R) (word : {word : Word // rep.toTable.Contains word}) :
    rep.toTable.wordWeight (rep.cellWeight weight) word.val =
      ∏ i, weight i ((rep.equiv word).val i) := by
  classical
  let cell := fun row => rep.cellWeight weight row (rep.value word.val row)
  calc
    ∏ row, cell row = ∏ row ∈ Finset.univ.map rep.address, cell row := by
      symm
      apply Finset.prod_subset (Finset.subset_univ _)
      intro row _ hrow
      apply rep.cellWeight_marked_other weight (word.property row)
      simpa only [Finset.mem_map, Finset.mem_univ, true_and] using hrow
    _ = ∏ i, cell (rep.address i) := Finset.prod_map _ _ _
    _ = ∏ i, weight i ((rep.equiv word).val i) := by
      apply Finset.prod_congr rfl
      intro i _
      change rep.cellWeight weight (rep.address i) (rep.value word.val (rep.address i)) = _
      rw [rep.cellWeight_marked_address weight i (word.property (rep.address i)),
        rep.read_eq word i]

/-- Equation (2), for arbitrary independent weights and any commutative
semiring. Only the accepting subtype needs to be finite. -/
theorem projection_identity [Fintype Row] [Fintype Word] [Fintype Index]
    [Fintype {input // rep.accepts input}] [CommSemiring R] (weight : Index → Letter → R) :
    rep.toTable.graphSum (rep.cellWeight weight) =
      ∑ input : {input // rep.accepts input}, ∏ i, weight i (input.val i) := by
  classical
  calc
    _ = ∑ word ∈ Finset.univ.filter rep.toTable.Contains,
        rep.toTable.wordWeight (rep.cellWeight weight) word := by
      unfold Table.graphSum
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro word _ hw
      apply rep.wordWeight_of_not_contains weight
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hw
    _ = ∑ word : {word : Word // rep.toTable.Contains word},
        rep.toTable.wordWeight (rep.cellWeight weight) word.val := by
      rw [← Finset.sum_subtype_eq_sum_filter]
      rw [Finset.subtype_univ]
    _ = _ := Fintype.sum_equiv rep.equiv _ _ (rep.wordWeight_of_contains weight)

/-- Assigning unit weights gives the natural-number count of accepting inputs. -/
theorem projection_count [Fintype Row] [Fintype Word] [Fintype Index]
    [Fintype {input // rep.accepts input}] :
    rep.toTable.graphSum (rep.cellWeight (fun (_ : Index) (_ : Letter) => (1 : ℕ))) =
      Fintype.card {input // rep.accepts input} := by
  rw [rep.projection_identity]
  simp

/-- A statement of the substitution as a semiring homomorphism, allowing
the coefficient map and the cell-to-variable projection to vary independently. -/
theorem projection_polynomial [Fintype Row] [Fintype Word] [Fintype Index]
    [Fintype {input // rep.accepts input}] [CommSemiring R] [CommSemiring S]
    (coeffMap : R →+* S) :
    MvPolynomial.eval₂Hom (MvPolynomial.C.comp coeffMap)
      (fun cell => rep.cellWeight (fun i a => MvPolynomial.X (i, a)) cell.1 cell.2)
      (rep.toTable.graphPolynomial R) =
        ∑ input : {input // rep.accepts input}, ∏ i,
          (MvPolynomial.X (i, input.val i) : MvPolynomial (Index × Letter) S) := by
  have h := rep.projection_identity
    (fun i a => (MvPolynomial.X (i, a) : MvPolynomial (Index × Letter) S))
  simpa only [Table.graphPolynomial, Table.graphSum, Table.wordWeight, map_sum, map_prod,
    MvPolynomial.eval₂Hom_X'] using h

end Representation

/-- The exponent vector records one variable, with exponent one, per coordinate. -/
noncomputable def inputExponent [Fintype Index] (input : Index → Letter) :
    Index × Letter →₀ ℕ :=
  ∑ i, Finsupp.single (i, input i) 1

theorem inputExponent_apply [Fintype Index] [DecidableEq Letter]
    (input : Index → Letter) (i : Index) (a : Letter) :
    inputExponent input (i, a) = if input i = a then 1 else 0 := by
  classical
  rw [inputExponent, Finsupp.finset_sum_apply, Finset.sum_eq_single i]
  · simp [Finsupp.single_apply]
  · intro j _ hj
    simp [Finsupp.single_apply, hj]
  · simp

theorem inputExponent_injective [Fintype Index] :
    Function.Injective (inputExponent : (Index → Letter) → Index × Letter →₀ ℕ) := by
  classical
  intro input other h
  funext i
  have hi := congrArg (fun d : Index × Letter →₀ ℕ => d (i, input i)) h
  have he : other i = input i := by
    by_contra hn
    simp [inputExponent_apply, hn] at hi
  exact he.symm

/-- Every target monomial has coefficient one if it encodes an accepting
input, and zero otherwise. -/
theorem inputPolynomial_coeff [Fintype Index] [CommSemiring R]
    (accepts : (Index → Letter) → Prop) [Fintype {input // accepts input}]
    (d : Index × Letter →₀ ℕ)
    [Decidable (∃ input : {input // accepts input}, inputExponent input.val = d)] :
    MvPolynomial.coeff d
      (∑ input : {input // accepts input}, ∏ i,
        (MvPolynomial.X (i, input.val i) : MvPolynomial (Index × Letter) R)) =
      if ∃ input : {input // accepts input}, inputExponent input.val = d then 1 else 0 := by
  classical
  have monomial (input : Index → Letter) :
      (∏ i, MvPolynomial.X (i, input i) : MvPolynomial (Index × Letter) R) =
        MvPolynomial.monomial (inputExponent input) 1 :=
    (MvPolynomial.monomial_sum_one _ _).symm
  simp only [monomial, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  by_cases hex : ∃ input : {input // accepts input}, inputExponent input.val = d
  · obtain ⟨input, hd⟩ := hex
    rw [if_pos ⟨input, hd⟩, Finset.sum_eq_single input]
    · rw [if_pos hd]
    · intro other _ hne
      apply if_neg
      intro he
      exact hne (Subtype.ext (inputExponent_injective (he.trans hd.symm)))
    · simp
  · rw [if_neg hex]
    exact Finset.sum_eq_zero (fun input _ => if_neg (fun hd => hex ⟨input, hd⟩))

section PolynomialGraphs

variable {E : Type*}

/-- Natural degree includes the zero polynomial at every cap. -/
abbrev BoundedPolynomial (E : Type*) [Semiring E] (k : ℕ) :=
  {p : Polynomial E // p.natDegree ≤ k}

/-- The first `k + 1` coefficients are the canonical finite encoding. -/
noncomputable def boundedPolynomialEquiv [Semiring E] (k : ℕ) :
    BoundedPolynomial E k ≃ (Fin (k + 1) → E) where
  toFun p i := p.val.coeff i
  invFun coeffs := ⟨∑ i : Fin (k + 1), Polynomial.monomial i (coeffs i), by
    exact Polynomial.natDegree_sum_le_of_forall_le _ _
      (fun i _ => (Polynomial.natDegree_monomial_le _).trans (Nat.le_of_lt_succ i.isLt))⟩
  left_inv p := by
    apply Subtype.ext
    change (∑ i : Fin (k + 1), Polynomial.monomial i (p.val.coeff i)) = p.val
    exact (Fin.sum_univ_eq_sum_range
      (fun i => Polynomial.monomial i (p.val.coeff i)) (k + 1)).trans
      (p.val.as_sum_range' _ (Nat.lt_succ_of_le p.property)).symm
  right_inv coeffs := by
    funext i
    change (∑ j : Fin (k + 1), Polynomial.monomial j (coeffs j)).coeff i = coeffs i
    rw [Polynomial.finset_sum_coeff, Finset.sum_eq_single i]
    · rw [Polynomial.coeff_monomial, if_pos rfl]
    · intro j _ hj
      rw [Polynomial.coeff_monomial, if_neg (fun h => hj (Fin.ext h))]
    · simp

noncomputable def boundedPolynomialFintype [Semiring E] [Fintype E] (k : ℕ) :
    Fintype (BoundedPolynomial E k) :=
  Fintype.ofEquiv _ (boundedPolynomialEquiv k).symm

attribute [local instance] boundedPolynomialFintype

/-- The graph has at most one polynomial representative at the paper's caps. -/
theorem boundedPolynomial_eval_injective [Field E] [Fintype E] (k : ℕ)
    (hk : k < Fintype.card E) :
    Function.Injective (fun p : BoundedPolynomial E k => p.val.eval) := by
  intro p q hpq
  apply Subtype.ext
  apply sub_eq_zero.mp
  apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _
    (f := id) Function.injective_id
  · intro a
    rw [id_eq, Polynomial.eval_sub, sub_eq_zero]
    exact congrFun hpq a
  · have hdeg : (p.val - q.val).natDegree ≤ k := by
      simpa only [max_self] using Polynomial.natDegree_sub_le_of_le p.property q.property
    exact hdeg.trans_lt hk

/-- The literal full-length Nisan--Wigderson polynomial of equation (1).
The table and the coefficient semiring are independent. -/
noncomputable def nisanWigderson (E : Type*) [CommSemiring E] [Fintype E]
    (R : Type*) [CommSemiring R] (k : ℕ) : MvPolynomial (E × E) R :=
  ∑ p : BoundedPolynomial E k, ∏ a : E, MvPolynomial.X (a, p.val.eval a)

/-- Equation (2) for the actual source polynomial, given a representation
of exactly its words and the local bit-reading property. -/
theorem nisanWigderson_projection [CommSemiring E] [Fintype E] [Fintype Index]
    [CommSemiring R] [CommSemiring S] {k : ℕ}
    (rep : Representation E E (BoundedPolynomial E k) Index Bool)
    [Fintype {input // rep.accepts input}]
    (hasEval : ∀ p a, rep.value p a = p.val.eval a) (coeffMap : R →+* S) :
    MvPolynomial.eval₂Hom (MvPolynomial.C.comp coeffMap)
      (fun cell => rep.cellWeight (fun i bit => MvPolynomial.X (i, bit)) cell.1 cell.2)
      (nisanWigderson E R k) =
        ∑ input : {input // rep.accepts input}, ∏ i,
          (MvPolynomial.X (i, input.val i) : MvPolynomial (Index × Bool) S) := by
  simpa only [Table.graphPolynomial, Table.graphSum, Table.wordWeight, nisanWigderson, hasEval]
    using rep.projection_polynomial coeffMap

/-- Each coefficient of the substituted Nisan--Wigderson polynomial is the
indicator of the accepting exponent vectors in the destination semiring. -/
theorem nisanWigderson_projection_coeff [CommSemiring E] [Fintype E] [Fintype Index]
    [CommSemiring R] [CommSemiring S] {k : ℕ}
    (rep : Representation E E (BoundedPolynomial E k) Index Bool)
    [Fintype {input // rep.accepts input}]
    (hasEval : ∀ p a, rep.value p a = p.val.eval a) (coeffMap : R →+* S)
    (d : Index × Bool →₀ ℕ)
    [Decidable (∃ input : {input // rep.accepts input}, inputExponent input.val = d)] :
    MvPolynomial.coeff d
      (MvPolynomial.eval₂Hom (MvPolynomial.C.comp coeffMap)
        (fun cell => rep.cellWeight (fun i bit => MvPolynomial.X (i, bit)) cell.1 cell.2)
        (nisanWigderson E R k)) =
      if ∃ input : {input // rep.accepts input}, inputExponent input.val = d then 1 else 0 := by
  rw [nisanWigderson_projection rep hasEval coeffMap]
  exact inputPolynomial_coeff rep.accepts d

end PolynomialGraphs

#print axioms Representation.wordWeight_of_not_contains
#print axioms Representation.wordWeight_of_contains
#print axioms Representation.projection_identity
#print axioms Representation.projection_count
#print axioms Representation.projection_polynomial
#print axioms inputPolynomial_coeff
#print axioms boundedPolynomialEquiv
#print axioms boundedPolynomial_eval_injective
#print axioms nisanWigderson_projection
#print axioms nisanWigderson_projection_coeff

end Andreev.Projection
