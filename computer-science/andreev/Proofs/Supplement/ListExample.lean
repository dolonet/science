import ListProjection

/-! A table over F₁₇ with four affine fits and two symbols for each
label at every data row. Flipping one label preserves all fits. -/

namespace DG29.NW.ListExample

open Andreev.Projection DG285.Plane
open scoped BigOperators

local instance : Fact (Nat.Prime 17) := ⟨by decide⟩

abbrev K := ZMod 17
abbrev Ends := K × K

def eval (ab : Ends) (x : K) : K := ab.1 + (ab.2 - ab.1) * x

def labels (flipped : Bool) (i : Fin 3) (b : Bool) : Finset K :=
  match i, b with
  | 0, false => if flipped then {0} else {0, 2}
  | 0, true => if flipped then {16, 1, 2} else {16, 1}
  | 1, false => {0, 15}
  | 1, true => {3, 1}
  | 2, false => {0, 1}
  | 2, true => {4, 14}

def address : Fin 3 ↪ K where
  toFun i := (i.val + 2 : ℕ)
  inj' := by
    intro i j
    fin_cases i <;> fin_cases j <;> decide

def marked (flipped : Bool) (x y : K) : Prop :=
  if x = 0 ∨ x = 1 then y = 0 ∨ y = 1
  else if x = 2 then y ∈ labels flipped 0 false ∨ y ∈ labels flipped 0 true
  else if x = 3 then y ∈ labels flipped 1 false ∨ y ∈ labels flipped 1 true
  else if x = 4 then y ∈ labels flipped 2 false ∨ y ∈ labels flipped 2 true
  else True

def table (flipped : Bool) : Table K K Ends := ⟨eval, marked flipped⟩

theorem marked_at_address (flipped : Bool) (i : Fin 3) (y : K) :
    marked flipped (address i) y ↔ y ∈ labels flipped i false ∨ y ∈ labels flipped i true := by
  fin_cases i <;>
    simp [marked, show address 0 = 2 by decide, show address 1 = 3 by decide,
      show address 2 = 4 by decide, show (2 : K) ≠ 0 by decide,
      show (2 : K) ≠ 1 by decide, show (3 : K) ≠ 0 by decide,
      show (3 : K) ≠ 1 by decide, show (3 : K) ≠ 2 by decide,
      show (4 : K) ≠ 0 by decide, show (4 : K) ≠ 1 by decide,
      show (4 : K) ≠ 2 by decide, show (4 : K) ≠ 3 by decide]

def lists (flipped : Bool) : LabeledLists address (table flipped).marked where
  symbols := labels flipped
  partition := marked_at_address flipped
  disjoint i := by
    cases flipped <;> fin_cases i <;> decide

theorem label_sizes (i : Fin 3) (b : Bool) : (labels false i b).card = 2 := by
  fin_cases i <;> cases b <;> decide

private def fieldBit : Bool → K
  | false => 0
  | true => 1

private def input (a b : Bool) (i : Fin 3) : Bool :=
  if i = 0 then a else if i = 1 then b else xor a b

def acceptsXor (bits : Fin 3 → Bool) : Prop := bits 2 = xor (bits 0) (bits 1)

private theorem valid_input (a b : Bool) : acceptsXor (input a b) := by
  cases a <;> cases b <;> unfold acceptsXor <;> decide

private theorem input_valid {bits : Fin 3 → Bool} (h : acceptsXor bits) :
    input (bits 0) (bits 1) = bits := by
  funext i
  fin_cases i
  · rfl
  · rfl
  · exact h.symm

private theorem named_reads (a b : Bool) (i : Fin 3) :
    eval (fieldBit a, fieldBit b) (address i) ∈ labels false i (input a b i) := by
  cases a <;> cases b <;> fin_cases i <;> decide

private theorem marked_line (a b : Bool) (x : K) :
    marked false x (eval (fieldBit a, fieldBit b) x) := by
  by_cases h0 : x = 0
  · subst x
    cases a <;> cases b <;> unfold marked <;> decide
  by_cases h1 : x = 1
  · subst x
    cases a <;> cases b <;> unfold marked <;> decide
  by_cases h2 : x = 2
  · subst x
    cases a <;> cases b <;> unfold marked <;> decide
  by_cases h3 : x = 3
  · subst x
    cases a <;> cases b <;> unfold marked <;> decide
  by_cases h4 : x = 4
  · subst x
    cases a <;> cases b <;> unfold marked <;> decide
  simp [marked, h0, h1, h2, h3, h4]

private theorem endpoints {ab : Ends} (h : (table false).Contains ab) :
    (ab.1 = 0 ∨ ab.1 = 1) ∧ (ab.2 = 0 ∨ ab.2 = 1) := by
  constructor
  · simpa [table, marked, eval, show (0 : K) ≠ 1 by decide] using h 0
  · simpa [table, marked, eval, show (1 : K) ≠ 0 by decide, add_sub_cancel] using h 1

private def decodeBit (y : K) : Bool := decide (y = 1)

private theorem bit_roundtrip {y : K} (h : y = 0 ∨ y = 1) :
    fieldBit (decodeBit y) = y := by
  rcases h with rfl | rfl <;> decide

private def fitEquiv : {ab // (table false).Contains ab} ≃ {bits // acceptsXor bits} where
  toFun ab := ⟨input (decodeBit ab.val.1) (decodeBit ab.val.2), valid_input _ _⟩
  invFun bits := ⟨(fieldBit (bits.val 0), fieldBit (bits.val 1)), marked_line _ _⟩
  left_inv ab := Subtype.ext (Prod.ext (bit_roundtrip (endpoints ab.property).1)
    (bit_roundtrip (endpoints ab.property).2))
  right_inv bits := by
    apply Subtype.ext
    have readBit (b : Bool) : decodeBit (fieldBit b) = b := by cases b <;> decide
    simp only [readBit]
    exact input_valid bits.property

private theorem fit_reads (ab : {ab // (table false).Contains ab}) (i : Fin 3) :
    eval ab.val (address i) ∈ labels false i ((fitEquiv ab).val i) := by
  have h := named_reads (decodeBit ab.val.1) (decodeBit ab.val.2) i
  simpa only [bit_roundtrip (endpoints ab.property).1, bit_roundtrip (endpoints ab.property).2]
    using h

private def coeffToEnds : (Fin 2 → K) ≃ Ends where
  toFun coeff := (coeff 0, coeff 0 + coeff 1)
  invFun ab i := if i = 0 then ab.1 else ab.2 - ab.1
  left_inv coeff := by
    funext i
    fin_cases i <;> simp
  right_inv ab := by
    apply Prod.ext
    · rfl
    · change ab.1 + (ab.2 - ab.1) = ab.2
      ring

noncomputable def polyEnds : BoundedPolynomial K 1 ≃ Ends :=
  (boundedPolynomialEquiv 1).trans coeffToEnds

theorem polyEnds_eval (p : BoundedPolynomial K 1) (x : K) :
    eval (polyEnds p) x = p.val.eval x := by
  have hp : (∑ i : Fin 2, Polynomial.monomial i (p.val.coeff i)) = p.val :=
    congrArg Subtype.val ((boundedPolynomialEquiv 1).left_inv p)
  calc
    eval (polyEnds p) x = (∑ i : Fin 2, Polynomial.monomial i (p.val.coeff i)).eval x := by
      rw [Fin.sum_univ_two, Polynomial.eval_add, Polynomial.eval_monomial,
        Polynomial.eval_monomial]
      change p.val.coeff 0 + (p.val.coeff 0 + p.val.coeff 1 - p.val.coeff 0) * x =
        p.val.coeff 0 * x^0 + p.val.coeff 1 * x^1
      ring
    _ = p.val.eval x := by rw [hp]

def polynomialTable (flipped : Bool) : Table K K (BoundedPolynomial K 1) :=
  ⟨fun p x => p.val.eval x, marked flipped⟩

private noncomputable def polynomialFitEquiv :
    {p // (polynomialTable false).Contains p} ≃ {ab // (table false).Contains ab} :=
  Equiv.subtypeEquiv polyEnds (by
    intro p
    change (∀ x, marked false x (p.val.eval x)) ↔ ∀ x, marked false x (eval (polyEnds p) x)
    simp only [polyEnds_eval])

/-- The example passed to the projection layer uses actual polynomials of
degree at most one as its word type. -/
noncomputable def polynomialRepresentation :
    Representation K K (BoundedPolynomial K 1) (Fin 3) Bool :=
  LabeledLists.toRepresentation (table := polynomialTable false) (lists false)
    acceptsXor (polynomialFitEquiv.trans fitEquiv) (by
      intro p i
      change p.val.val.eval (address i) ∈ labels false i ((fitEquiv (polynomialFitEquiv p)).val i)
      rw [← polyEnds_eval p.val]
      exact fit_reads (polynomialFitEquiv p) i)


/-- The example genuinely falls outside the older singleton-symbol
interface, already at the first addressed row. -/
theorem not_singleton : ¬ Symbols polynomialRepresentation := by
  intro h
  obtain ⟨sym, hsym, _⟩ := h 0
  have hs : ({0, 1, 2} : Finset K) ⊆ Finset.univ.image sym := by
    intro y hy
    have hm : marked false (address 0) y := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl <;> unfold marked <;> decide
    obtain ⟨b, hb⟩ := (hsym y).mp hm
    exact Finset.mem_image.mpr ⟨b, Finset.mem_univ _, hb.symm⟩
  have hcard := (Finset.card_le_card hs).trans Finset.card_image_le
  have hthree : ({0, 1, 2} : Finset K).card = 3 := by decide
  rw [hthree, Finset.card_univ, Fintype.card_bool] at hcard
  omega

theorem cutoff : johnson 17 = 1 := by decide

/-- At every cell the allowed-symbol predicate is unchanged by the flip. -/
theorem same_table (x y : K) : marked false x y ↔ marked true x y := by
  unfold marked
  split
  · rfl
  split
  · simp [labels, or_assoc, or_left_comm, or_comm]
  rfl

/-- The line with endpoints 0 and 1 still fits, but its first data bit changes. -/
theorem flipped_read : (table true).Contains (0, 1) ∧
    (lists false).read 0 (eval (0, 1) (address 0)) = false ∧
    (lists true).read 0 (eval (0, 1) (address 0)) = true := by
  refine ⟨fun x => (same_table x _).mp (marked_line false true x), ?_, ?_⟩
  · apply LabeledLists.read_of_mem
    decide
  · apply LabeledLists.read_of_mem
    decide

/-- The same polynomial witnesses the failure of every local readout law
that uses the flipped labels and retains the original XOR predicate. -/
theorem flipped_obstructs_read_eq
    (e : {p // (polynomialTable true).Contains p} ≃ {bits // acceptsXor bits}) :
    ¬ ∀ (p : {p // (polynomialTable true).Contains p}) i,
      (lists true).read i (p.val.val.eval (address i)) = (e p).val i := by
  let p := polyEnds.symm (0, 1)
  have heval (x : K) : p.val.eval x = eval (0, 1) x := by
    rw [← polyEnds_eval p, show polyEnds p = (0, 1) from polyEnds.apply_symm_apply _]
  have hfit : (polynomialTable true).Contains p := fun x => by
    change marked true x (p.val.eval x)
    rw [heval]
    exact flipped_read.1 x
  let w : {p // (polynomialTable true).Contains p} := ⟨p, hfit⟩
  have h0 : (lists true).read 0 (eval (0, 1) (address 0)) = true := flipped_read.2.2
  have h1 : (lists true).read 1 (eval (0, 1) (address 1)) = true := by
    apply LabeledLists.read_of_mem
    decide
  have h2 : (lists true).read 2 (eval (0, 1) (address 2)) = true := by
    apply LabeledLists.read_of_mem
    decide
  intro h
  have bit_eq (i : Fin 3) : (lists true).read i (eval (0, 1) (address i)) = (e w).val i := by
    rw [← heval]
    exact h w i
  have hv := (e w).property
  have b0 := (bit_eq 0).symm.trans h0
  have b1 := (bit_eq 1).symm.trans h1
  have b2 := (bit_eq 2).symm.trans h2
  exact (by decide : true ≠ false) (b2.symm.trans (hv.trans (congrArg₂ xor b0 b1)))

private def bitsEquiv : (Bool × Bool) ≃ {bits // acceptsXor bits} where
  toFun ab := ⟨input ab.1 ab.2, valid_input _ _⟩
  invFun bits := (bits.val 0, bits.val 1)
  left_inv _ := rfl
  right_inv bits := Subtype.ext (input_valid bits.property)

open MvPolynomial in
/-- The explicit weighted sum for the original lists at the Johnson cutoff. -/
theorem weighted_identity (R : Type) [CommSemiring R] :
    eval₂Hom C
      (fun cell => polynomialRepresentation.cellWeight
        (fun i b => X (i, b)) cell.1 cell.2)
      (nisanWigderson K R (johnson 17)) =
      X ((0 : Fin 3), false) * X (1, false) * X (2, false) +
      X (0, false) * X (1, true) * X (2, true) +
      X (0, true) * X (1, false) * X (2, true) +
      X (0, true) * X (1, true) * X (2, false) := by
  classical
  rw [cutoff]
  calc
    _ = ∑ bits : {bits // acceptsXor bits}, ∏ i : Fin 3, X (i, bits.val i) :=
      nisanWigderson_projection polynomialRepresentation (fun _ _ => rfl) (RingHom.id R)
    _ = ∑ ab : Bool × Bool, ∏ i : Fin 3, X (i, input ab.1 ab.2 i) :=
      (Fintype.sum_equiv bitsEquiv _ _ (fun _ => rfl)).symm
    _ = _ := by
      simp only [Fintype.sum_prod_type, Fintype.sum_bool, Fin.prod_univ_succ,
        Fin.prod_univ_zero, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, mul_one]
      norm_num [input]
      simp; ring

#print axioms flipped_obstructs_read_eq
#print axioms weighted_identity
#print axioms polyEnds_eval
#print axioms polynomialRepresentation
#print axioms not_singleton
#print axioms label_sizes
#print axioms cutoff
#print axioms same_table
#print axioms flipped_read

end DG29.NW.ListExample
