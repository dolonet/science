import ProgramCost

/-! Finite bounds from the available lists at data and switch rows. -/

open Polynomial
open scoped BigOperators
open Andreev.Projection (BoundedPolynomial)

namespace DG285.ProgramCost

noncomputable section

variable {K Index : Type*} [Field K] [Fintype K] [DecidableEq K] [Fintype Index]
variable {S : Finset K} {s k : ℕ}

/-- Distinct input predicates represented by programs, with a common accepted input. -/
structure Family (T : Table S s) (k : ℕ) (Index : Type*) where
  predicate : Index ↪ (Input s → Prop)
  setting : Index → Program S
  realizes : ∀ i x, Accepts T k (setting i) x ↔ predicate i x
  commonInput : Input s
  common : ∀ i, predicate i commonInput

variable {T : Table S s} (family : Family T k Index)

theorem Family.setting_injective : Function.Injective family.setting := by
  intro i j heq
  apply family.predicate.injective
  funext x
  exact propext (by rw [← family.realizes, ← family.realizes, heq])

private theorem Family.exists_fits (i : Index) :
    Accepts T k (family.setting i) family.commonInput :=
  (family.realizes i family.commonInput).mpr (family.common i)

private def Family.polynomial : Index ↪ BoundedPolynomial K k where
  toFun i := Classical.choose (family.exists_fits i)
  inj' := by
    intro i j heq
    apply family.setting_injective
    funext z
    have hi := ((Classical.choose_spec (family.exists_fits i)).2.2 z).2
    have hj := ((Classical.choose_spec (family.exists_fits j)).2.2 z).2
    change Classical.choose (family.exists_fits i) = Classical.choose (family.exists_fits j) at heq
    rw [heq, hj] at hi
    exact hi.symm

private theorem Family.polynomial_fits (i : Index) :
    ProgramTableFits T (family.setting i) family.commonInput (family.polynomial i) :=
  Classical.choose_spec (family.exists_fits i)

/-- Distinct functions require distinct programs. -/
theorem Family.card_le_program_pow : Fintype.card Index ≤ 2 ^ S.card := by
  simpa only [Program, Fintype.card_fun, Fintype.card_coe, ZMod.card] using
    Fintype.card_le_of_injective family.setting family.setting_injective

/-- Distinct functions accepting the common input require distinct polynomials. -/
theorem Family.card_le_field_pow : Fintype.card Index ≤ Fintype.card K ^ (k + 1) :=
  DG285.Capacity.card_le_field_pow family.polynomial

/-- Any `k+1` selected switches give the product of their union sizes. -/
theorem Family.card_le_switch_product (selected : Fin (k + 1) ↪ S) :
    Fintype.card Index ≤ ∏ i, (T.switchAvailable (selected i)).card :=
  DG285.Capacity.card_le_list_product family.polynomial
    (selected.trans ⟨Subtype.val, Subtype.val_injective⟩) (T.switchAvailable ∘ selected)
    (fun j i => ((family.polynomial_fits j).2.2 (selected i)).1)

private theorem card_switch_available (T : Table S s) (z : S) (H : ℕ)
    (h : ∀ b, ((T.switchAvailable z).filter (fun a => T.label z a = b)).card ≤ H) :
    (T.switchAvailable z).card ≤ 2 * H := by
  have hlabel (a : K) : (¬ T.label z a = 0) ↔ T.label z a = 1 := by
    generalize T.label z a = b
    have hb : ∀ b : ZMod 2, (¬ b = 0) ↔ b = 1 := by decide
    exact hb b
  rw [← Finset.filter_card_add_filter_neg_card_eq_card (s := T.switchAvailable z)
    (p := fun a => T.label z a = 0)]
  simp_rw [hlabel]
  have h0 := h 0
  have h1 := h 1
  omega

/-- If each label at every switch has at most `H ≥ 1` symbols, the same
field-width bound holds whether or not there are `k+1` switches. -/
theorem Family.card_le_switch_width_pow (H : ℕ) (hH : 1 ≤ H)
    (h : ∀ z b, ((T.switchAvailable z).filter (fun a => T.label z a = b)).card ≤ H) :
    Fintype.card Index ≤ (2 * H) ^ (k + 1) := by
  by_cases hb : k + 1 ≤ S.card
  · have hs : Fintype.card (Fin (k + 1)) ≤ Fintype.card S := by simpa using hb
    obtain ⟨selected⟩ := Function.Embedding.nonempty_of_card_le hs
    calc
      _ ≤ ∏ i, (T.switchAvailable (selected i)).card := family.card_le_switch_product selected
      _ ≤ ∏ _i : Fin (k + 1), 2 * H :=
        Finset.prod_le_prod' (fun i _ => card_switch_available T (selected i) H (h (selected i)))
      _ = _ := by simp
  · calc
      _ ≤ 2 ^ S.card := family.card_le_program_pow
      _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ _ := Nat.pow_le_pow_left (by omega) _

private def mixedAddress {J : Type*} (selected : J ↪ K)
    (separate : ∀ i j, T.dataAddress i ≠ selected j) : (Fin s ⊕ J) ↪ K where
  toFun := Sum.elim T.dataAddress selected
  inj' := by
    intro a b h
    cases a with
    | inl i =>
      cases b with
      | inl j => exact congrArg Sum.inl (T.dataAddress.injective h)
      | inr j => exact (separate i j h).elim
    | inr i =>
      cases b with
      | inl j => exact (separate j i h.symm).elim
      | inr j => exact congrArg Sum.inr (selected.injective h)

private theorem card_le_address_product {J : Type*} [Fintype J] [DecidableEq J]
    (enough : k + 1 ≤ Fintype.card J)
    (address : J ↪ K) (allowed : J → Finset K)
    (hallowed : ∀ i j, (family.polynomial i).val.eval (address j) ∈ allowed j) :
    Fintype.card Index ≤ ∏ j, (allowed j).card := by
  let values (i : Index) (j : J) : allowed j :=
    ⟨(family.polynomial i).val.eval (address j), hallowed i j⟩
  have hinj : Function.Injective values := by
    intro i j h
    apply family.polynomial.injective
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _
      (f := address) address.injective
    · intro a
      rw [eval_sub, sub_eq_zero]
      exact congrArg Subtype.val (congrFun h a)
    · apply lt_of_le_of_lt
      · simpa only [max_self] using
          Polynomial.natDegree_sub_le_of_le (family.polynomial i).property (family.polynomial j).property
      · omega
  simpa only [Fintype.card_pi, Fintype.card_coe] using Fintype.card_le_of_injective values hinj

/-- If the data rows alone determine the polynomial, their zero-input product
already bounds the represented family. -/
theorem Family.card_le_data_product (enough : k + 1 ≤ s) :
    Fintype.card Index ≤ ∏ i, (T.dataList i (family.commonInput i)).card :=
  card_le_address_product family (by simpa using enough) T.dataAddress
    (fun i => T.dataList i (family.commonInput i))
    (fun i j => (family.polynomial_fits i).2.1 j)

/-- Combining all data rows with selected switches gives the mixed product. -/
theorem Family.card_le_mixed_product {J : Type*} [Fintype J] [DecidableEq J]
    (selected : J ↪ S) (enough : k + 1 ≤ s + Fintype.card J) :
    Fintype.card Index ≤ (∏ i, (T.dataList i (family.commonInput i)).card) *
      ∏ j, (T.switchAvailable (selected j)).card := by
  let allowed : Fin s ⊕ J → Finset K :=
    Sum.elim (fun i => T.dataList i (family.commonInput i)) (T.switchAvailable ∘ selected)
  let address : J ↪ K := selected.trans ⟨Subtype.val, Subtype.val_injective⟩
  have separate (i : Fin s) (j : J) : T.dataAddress i ≠ address j := by
    intro h
    exact T.dataOutsideSwitch i (h.symm ▸ (selected j).property)
  have heval (i : Index) (j : Fin s ⊕ J) :
      (family.polynomial i).val.eval (mixedAddress address separate j) ∈ allowed j := by
    cases j with
    | inl j => exact (family.polynomial_fits i).2.1 j
    | inr j => exact ((family.polynomial_fits i).2.2 (selected j)).1
  simpa only [Fintype.prod_sum_type] using
    card_le_address_product family (by simpa using enough)
      (mixedAddress address separate) allowed heval

/-- Add arbitrary field addresses to the data rows when the latter alone
do not determine the fitted polynomial. -/
theorem Family.card_le_data_mul_field_pow (hk : k < Fintype.card K) (hs : s ≤ k + 1) :
    Fintype.card Index ≤ (∏ i, (T.dataList i (family.commonInput i)).card) *
      Fintype.card K ^ (k + 1 - s) := by
  let dataRows : Finset K := (Finset.univ : Finset (Fin s)).map T.dataAddress
  have hcard : dataRows.card = s := by simp [dataRows]
  have hselect : Fintype.card (Fin (k + 1 - s)) ≤ Fintype.card (↥dataRowsᶜ) := by
    simpa only [Fintype.card_fin, Fintype.card_coe, Finset.card_compl, hcard] using
      Nat.sub_le_sub_right (Nat.succ_le_of_lt hk) s
  obtain ⟨selected⟩ := Function.Embedding.nonempty_of_card_le hselect
  let address : Fin (k + 1 - s) ↪ K := selected.trans ⟨Subtype.val, Subtype.val_injective⟩
  have separate (i : Fin s) (j : Fin (k + 1 - s)) : T.dataAddress i ≠ address j := by
    have hmem : T.dataAddress i ∈ dataRows :=
      Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩
    change T.dataAddress i ≠ (selected j : K)
    intro h
    exact Finset.mem_compl.mp (selected j).property (h ▸ hmem)
  let allowed : Fin s ⊕ Fin (k + 1 - s) → Finset K :=
    Sum.elim (fun i => T.dataList i (family.commonInput i)) (fun _ => Finset.univ)
  have enough : k + 1 ≤ Fintype.card (Fin s ⊕ Fin (k + 1 - s)) := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  have heval (i : Index) (j : Fin s ⊕ Fin (k + 1 - s)) :
      (family.polynomial i).val.eval (mixedAddress address separate j) ∈ allowed j := by
    cases j with
    | inl j => exact (family.polynomial_fits i).2.1 j
    | inr j => exact Finset.mem_univ _
  have bound := card_le_address_product family enough (mixedAddress address separate) allowed heval
  rw [Fintype.prod_sum_type] at bound
  simpa [allowed] using bound

private theorem same_polynomial_same_input {u v : Program S} {x y : Input s}
    {f : BoundedPolynomial K k}
    (fx : ProgramTableFits T u x f) (fy : ProgramTableFits T v y f) : x = y := by
  funext i
  have hx := fx.2.1 i
  have hy := fy.2.1 i
  rcases hxi : x i with _ | _ <;> rcases hyi : y i with _ | _
  · rfl
  · rw [hxi] at hx
    rw [hyi] at hy
    exact (Finset.disjoint_left.mp (T.disjointData i) hx hy).elim
  · rw [hxi] at hx
    rw [hyi] at hy
    exact (Finset.disjoint_left.mp (T.disjointData i) hy hx).elim
  · rfl

/-- Two accepted inputs differing at only one singleton data row force
degree at least the number of the other data rows. -/
theorem singleton_data_degree_bound (T : Table S s) (u : Program S)
    (x y : Input s) (different : x ≠ y) (j : Fin s)
    (agree : ∀ i, i ≠ j → x i = y i)
    (singleton : ∀ i b, (T.dataList i b).card ≤ 1)
    (hx : Accepts T k u x) (hy : Accepts T k u y) : s - 1 ≤ k := by
  classical
  obtain ⟨f, hf⟩ := hx
  obtain ⟨g, hg⟩ := hy
  by_contra hdegree
  have heq : f = g := by
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _
      (f := fun i : {i : Fin s // i ≠ j} => T.dataAddress i.val)
      (T.dataAddress.injective.comp Subtype.val_injective)
    · intro i
      rw [eval_sub, sub_eq_zero]
      have hfi := hf.2.1 i.val
      have hgi := hg.2.1 i.val
      rw [← agree i.val i.property] at hgi
      exact Finset.card_le_one_iff.mp (singleton i.val (x i.val)) hfi hgi
    · have hcard : Fintype.card {i : Fin s // i ≠ j} = s - 1 := by
        rw [Fintype.card_subtype_compl (fun i => i = j), Fintype.card_subtype_eq, Fintype.card_fin]
      rw [hcard]
      apply lt_of_le_of_lt
      · simpa only [max_self] using Polynomial.natDegree_sub_le_of_le f.property g.property
      · omega
  exact different (same_polynomial_same_input hf (heq.symm ▸ hg))

/-- The nonzero inputs of OR give distinct fitted polynomials, counted
using any `k+1` data rows and the unions of their two lists. -/
theorem or_data_width_bound (T : Table S s) (u : Program S) (hk : k < s) (H : ℕ)
    (small : ∀ i b, (T.dataList i b).card ≤ H)
    (accepted : ∀ x : Input s, x ≠ (fun _ => false) → Accepts T k u x) :
    2 ^ s - 1 ≤ (2 * H) ^ (k + 1) := by
  classical
  let inputs := {x : Input s // x ≠ fun _ => false}
  let polynomial : inputs ↪ BoundedPolynomial K k :=
    { toFun := fun x => Classical.choose (accepted x x.property)
      inj' := by
        intro x y heq
        have hx := Classical.choose_spec (accepted x x.property)
        have hy := Classical.choose_spec (accepted y y.property)
        change Classical.choose (accepted x x.property) =
          Classical.choose (accepted y y.property) at heq
        exact Subtype.ext (same_polynomial_same_input hx (heq.symm ▸ hy)) }
  let selected := Fin.castLEEmb (Nat.succ_le_of_lt hk)
  let allowed (i : Fin (k + 1)) :=
    T.dataList (selected i) false ∪ T.dataList (selected i) true
  have hallowed (x : inputs) (i : Fin (k + 1)) :
      (polynomial x).val.eval (T.dataAddress (selected i)) ∈ allowed i := by
    have hm := (Classical.choose_spec (accepted x x.property)).2.1 (selected i)
    apply Finset.mem_union.mpr
    rcases hx : x.val (selected i) with _ | _
    · exact Or.inl (hx ▸ hm)
    · exact Or.inr (hx ▸ hm)
  have hc : Fintype.card inputs = 2 ^ s - 1 := by
    dsimp [inputs]
    rw [Fintype.card_subtype_compl (fun x : Input s => x = fun _ => false),
      Fintype.card_subtype_eq]
    simp [Input]
  rw [← hc]
  calc
    _ ≤ ∏ i, (allowed i).card := DG285.Capacity.card_le_list_product polynomial
      (selected.trans T.dataAddress) allowed hallowed
    _ ≤ ∏ _i : Fin (k + 1), 2 * H := by
      apply Finset.prod_le_prod'
      intro i _
      have hfalse := small (selected i) false
      have htrue := small (selected i) true
      exact (Finset.card_union_le _ _).trans (by omega)
    _ = _ := by simp

#print axioms Family.card_le_program_pow
#print axioms Family.card_le_field_pow
#print axioms Family.card_le_switch_product
#print axioms Family.card_le_switch_width_pow
#print axioms Family.card_le_data_product
#print axioms Family.card_le_mixed_product
#print axioms Family.card_le_data_mul_field_pow
#print axioms singleton_data_degree_bound
#print axioms or_data_width_bound

end
end DG285.ProgramCost
