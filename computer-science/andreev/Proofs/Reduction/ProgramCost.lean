import Andreev.Padding
import Capacity

/-! Finite polynomial-table lower bounds for the program-switch converse. -/

open Polynomial
open Andreev (rootProduct rootProduct_ne_zero natDegree_rootProduct
  eval_rootProduct_eq_zero_iff rootProduct_dvd_of_vanishing)
open Andreev.Projection (BoundedPolynomial boundedPolynomialFintype)

namespace DG285.ProgramCost

noncomputable section

variable {K : Type*} [Field K]

/-- Bounded polynomials vanishing at every address of `Z`. -/
def Vanishing (k : ℕ) (Z : Finset K) :=
  {g : BoundedPolynomial K k // ∀ z ∈ Z, g.val.eval z = 0}

instance [Fintype K] (k : ℕ) (Z : Finset K) : Fintype (Vanishing k Z) := by
  classical
  letI : Fintype (BoundedPolynomial K k) := boundedPolynomialFintype k
  unfold Vanishing
  infer_instance

private theorem card_bounded [Fintype K] (n : ℕ) :
    @Fintype.card (BoundedPolynomial K n) (boundedPolynomialFintype n) =
      Fintype.card K ^ (n + 1) := by
  letI : Fintype (BoundedPolynomial K n) := boundedPolynomialFintype n
  exact (Fintype.card_congr (Andreev.Projection.boundedPolynomialEquiv n)).trans (by simp)

private def vanishingEquiv {k : ℕ} (Z : Finset K) (hZ : Z.card ≤ k) :
    BoundedPolynomial K (k - Z.card) ≃ Vanishing k Z := by
  let encode (p : BoundedPolynomial K (k - Z.card)) : Vanishing k Z :=
    ⟨⟨rootProduct Z * p.val, by
      have hd := @natDegree_mul_le K _ (rootProduct Z) p.val
      rw [natDegree_rootProduct] at hd
      exact hd.trans (by have := p.property; omega)⟩, by
        intro z hz
        rw [eval_mul, (eval_rootProduct_eq_zero_iff Z z).mpr hz, zero_mul]⟩
  apply Equiv.ofBijective encode
  constructor
  · intro p p' h
    exact Subtype.ext (mul_left_cancel₀ (rootProduct_ne_zero Z)
      (congrArg (fun g : Vanishing k Z => g.val.val) h))
  · intro g
    obtain ⟨p, hp⟩ := rootProduct_dvd_of_vanishing Z g.val.val g.property
    have hd : p.natDegree ≤ k - Z.card := by
      by_cases hp0 : p = 0
      · simp [hp0]
      · have hb := g.val.property
        rw [hp, natDegree_mul (rootProduct_ne_zero Z) hp0, natDegree_rootProduct] at hb
        omega
    exact ⟨⟨p, hd⟩, Subtype.ext (Subtype.ext hp.symm)⟩

/-- This includes the case where the set of forced roots exceeds the degree cap. -/
theorem card_vanishing [Fintype K] (k : ℕ) (Z : Finset K) :
    Fintype.card (Vanishing k Z) = Fintype.card K ^ (k + 1 - Z.card) := by
  classical
  by_cases hZ : Z.card ≤ k
  · letI : Fintype (BoundedPolynomial K (k - Z.card)) := boundedPolynomialFintype _
    rw [← Fintype.card_congr (vanishingEquiv Z hZ), card_bounded]
    congr 1
    omega
  · let zero : Vanishing k Z := ⟨⟨0, by simp⟩, by simp⟩
    have eq_zero (g : Vanishing k Z) : g = zero := by
      apply Subtype.ext
      apply Subtype.ext
      change g.val.val = 0
      apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _
        (f := fun z : Z => (z : K)) Subtype.val_injective
      · intro z
        exact g.property z z.property
      · simpa only [Fintype.card_coe] using
          lt_of_le_of_lt g.val.property (Nat.lt_of_not_ge hZ)
    let e : Vanishing k Z ≃ Unit :=
      { toFun := fun _ => ()
        invFun := fun _ => zero
        left_inv := fun g => (eq_zero g).symm
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr e, show k + 1 - Z.card = 0 by omega, pow_zero]
    rfl

variable [Fintype K] [DecidableEq K]

abbrev Program (S : Finset K) := S → ZMod 2
abbrev Input (s : ℕ) := Fin s → Bool

/-- At each switch, the label partitions the available values between the two
lists. Fixed constraints are checked on all other rows. Data lists are arbitrary
and their labels are disjoint. -/
structure Table (S : Finset K) (s : ℕ) where
  label : S → K → ZMod 2
  switchAvailable : S → Finset K
  fixedAllowed : K → Set K
  dataAddress : Fin s ↪ K
  dataOutsideSwitch : ∀ i, dataAddress i ∉ S
  dataList : Fin s → Bool → Finset K
  disjointData : ∀ i, Disjoint (dataList i false) (dataList i true)

variable {S : Finset K} {s k : ℕ}

def ProgramTableFits (T : Table S s) (u : Program S) (x : Input s)
    (f : BoundedPolynomial K k) : Prop :=
  (∀ z ∉ S, f.val.eval z ∈ T.fixedAllowed z) ∧
  (∀ i, f.val.eval (T.dataAddress i) ∈ T.dataList i (x i)) ∧
  (∀ z : S, f.val.eval (z : K) ∈ T.switchAvailable z ∧ T.label z (f.val.eval z) = u z)

def Covering (T : Table S s) : Prop :=
  ∀ z a, a ∈ T.switchAvailable z

def UniqueReadout (T : Table S s) (k : ℕ) : Prop :=
  ∀ u x, ∀ {f g : BoundedPolynomial K k},
    ProgramTableFits T u x f → ProgramTableFits T u x g → f = g

private def translate (f : BoundedPolynomial K k) (g : Vanishing k Sᶜ) :
    BoundedPolynomial K k :=
  ⟨f.val + g.val.val, by
    simpa only [max_self] using Polynomial.natDegree_add_le_of_le f.property g.val.property⟩

private theorem translate_injective (f : BoundedPolynomial K k) :
    Function.Injective (translate (S := S) f) := by
  intro g h heq
  apply Subtype.ext
  apply Subtype.ext
  exact add_left_cancel (congrArg Subtype.val heq)

private theorem translate_eval_off (f : BoundedPolynomial K k) (g : Vanishing k Sᶜ)
    {z : K} (hz : z ∉ S) : (translate f g).val.eval z = f.val.eval z := by
  change (f.val + g.val.val).eval z = f.val.eval z
  rw [eval_add, g.property z (Finset.mem_compl.mpr hz), add_zero]

private def readProgram (T : Table S s) (f : BoundedPolynomial K k) : Program S :=
  fun z => T.label z (f.val.eval z)

private theorem translate_fits (T : Table S s) (cover : Covering T) {u x f}
    (hf : ProgramTableFits (k := k) T u x f) (g : Vanishing k Sᶜ) :
    ProgramTableFits T (readProgram T (translate f g)) x (translate f g) := by
  refine ⟨?_, ?_, fun z => ⟨cover z _, rfl⟩⟩
  · intro z hz
    rw [translate_eval_off f g hz]
    exact hf.1 z hz
  · intro i
    rw [translate_eval_off f g (T.dataOutsideSwitch i)]
    exact hf.2.1 i

private theorem exponent_eq (S : Finset K) (k : ℕ) (hk : k < Fintype.card K) :
    k + 1 - Sᶜ.card = S.card - (Fintype.card K - k - 1) := by
  have hb : S.card ≤ Fintype.card K := Finset.card_le_univ S
  rw [Finset.card_compl]
  omega

private theorem card_program :
    Fintype.card (Program S) = 2 ^ S.card := by
  simp [Program, ZMod.card]

/-- The finite converse for covering switch lists. The readout uniqueness
must hold on all programs, and at least one fitted polynomial must exist. -/
theorem covering_switch_bound (T : Table S s) (cover : Covering T) (hk : k < Fintype.card K)
    (unique : UniqueReadout T k) (u : Program S) (x : Input s)
    (f : BoundedPolynomial K k) (hf : ProgramTableFits T u x f) :
    Fintype.card K ^ (S.card - (Fintype.card K - k - 1)) ≤ 2 ^ S.card := by
  have hinj : Function.Injective (fun g => readProgram T (translate f g)) := by
    intro g h heq
    change readProgram T (translate f g) = readProgram T (translate f h) at heq
    apply translate_injective f
    apply unique _ _ (translate_fits T cover hf g)
    rw [heq]
    exact translate_fits T cover hf h
  simpa only [card_vanishing, exponent_eq S k hk, card_program] using
    Fintype.card_le_of_injective _ hinj

/-- The linear parts of the affine switch labels act on the program bits. -/
def linearShift (linear : S → K →+ ZMod 2) (g : Vanishing k Sᶜ) : Program S :=
  fun z => linear z (g.val.val.eval z)

def AffineLabels (T : Table S s) (linear : S → K →+ ZMod 2) : Prop :=
  ∀ z a d, T.label z (a + d) = T.label z a + linear z d

theorem affineLabels_of_offset (T : Table S s) (linear : S → K →+ ZMod 2)
    (offset : Program S) (h : ∀ z a, T.label z a = offset z + linear z a) :
    AffineLabels T linear := by
  intro z a d
  simp only [h, map_add, add_assoc]

private theorem affine_translate_fits (T : Table S s) (cover : Covering T)
    {linear : S → K →+ ZMod 2} (affine : AffineLabels T linear) {u x f}
    (hf : ProgramTableFits (k := k) T u x f) (g : Vanishing k Sᶜ) :
    ProgramTableFits T (u + linearShift linear g) x (translate f g) := by
  have heq : readProgram T (translate f g) = u + linearShift linear g := by
    funext z
    change T.label z ((f.val + g.val.val).eval z) = u z + linear z (g.val.val.eval z)
    rw [eval_add, affine, (hf.2.2 z).2]
  rw [← heq]
  exact translate_fits T cover hf g

private def negVanishing (g : Vanishing k Sᶜ) : Vanishing k Sᶜ :=
  ⟨⟨-g.val.val, by simpa only [natDegree_neg] using g.val.property⟩,
    by
      intro z hz
      rw [eval_neg, g.property z hz, neg_zero]⟩

private theorem linearShift_neg (linear : S → K →+ ZMod 2) (g : Vanishing k Sᶜ) :
    linearShift linear (negVanishing g) = - linearShift linear g := by
  funext z
  change linear z ((-g.val.val).eval z) = -linear z (g.val.val.eval z)
  rw [eval_neg, map_neg]

def Accepts (T : Table S s) (k : ℕ) (u : Program S) (x : Input s) : Prop :=
  ∃ f : BoundedPolynomial K k, ProgramTableFits T u x f

/-- All input predicates agree under translation of the program by a shift
induced by a perturbation vanishing off the switches. -/
theorem affine_shift_accepts_iff (T : Table S s) (cover : Covering T)
    {linear : S → K →+ ZMod 2}
    (affine : AffineLabels T linear) (g : Vanishing k Sᶜ) (u : Program S) (x : Input s) :
    Accepts T k (u + linearShift linear g) x ↔ Accepts T k u x := by
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨translate f (negVanishing g), ?_⟩
    simpa only [linearShift_neg, add_neg_cancel_right] using
      affine_translate_fits T cover affine hf (negVanishing g)
  · rintro ⟨f, hf⟩
    exact ⟨translate f g, affine_translate_fits T cover affine hf g⟩

/-- If at least one fitted polynomial exists, distinct perturbations have
distinct linear shift vectors. -/
theorem linearShift_injective (T : Table S s) (cover : Covering T)
    {linear : S → K →+ ZMod 2}
    (affine : AffineLabels T linear) (unique : UniqueReadout T k)
    {u : Program S} {x : Input s} (accepts : Accepts T k u x) :
    Function.Injective (linearShift (k := k) linear) := by
  obtain ⟨f, hf⟩ := accepts
  intro g h heq
  apply translate_injective f
  apply unique _ _ (affine_translate_fits T cover affine hf g)
  rw [heq]
  exact affine_translate_fits T cover affine hf h

/-- Each represented function uses a disjoint family of programs of size
equal to the number of perturbations. The family of functions may be empty. -/
theorem affine_coset_bound {Index : Type*} [Fintype Index] (T : Table S s)
    (cover : Covering T) (hk : k < Fintype.card K) {linear : S → K →+ ZMod 2}
    (affine : AffineLabels T linear) (unique : UniqueReadout T k)
    (represented : Index ↪ (Input s → Prop)) (setting : Index → Program S)
    (realizes : ∀ i x, Accepts T k (setting i) x ↔ represented i x)
    (x₀ : Input s) (common : ∀ i, represented i x₀) :
    Fintype.card Index * Fintype.card K ^ (S.card - (Fintype.card K - k - 1)) ≤ 2 ^ S.card := by
  let assign (pair : Index × Vanishing k Sᶜ) : Program S :=
    setting pair.1 + linearShift linear pair.2
  have hinj : Function.Injective assign := by
    rintro ⟨i, g⟩ ⟨j, h⟩ heq
    change setting i + linearShift linear g = setting j + linearShift linear h at heq
    have hij : i = j := by
      apply represented.injective
      funext x
      apply propext
      rw [← realizes i x, ← realizes j x, ← affine_shift_accepts_iff T cover affine g,
        ← affine_shift_accepts_iff T cover affine h (setting j), heq]
    subst j
    have hg : Accepts T k (setting i) x₀ := (realizes i x₀).mpr (common i)
    exact Prod.ext rfl (linearShift_injective T cover affine unique hg (add_left_cancel heq))
  simpa only [Fintype.card_prod, card_vanishing, exponent_eq S k hk, card_program] using
    Fintype.card_le_of_injective assign hinj

/-- The integer form of `log₂ M ≤ r` for affine switches. -/
theorem affine_switch_bound {Index : Type*} [Fintype Index] (T : Table S s)
    (cover : Covering T) (hk : k < Fintype.card K) {linear : S → K →+ ZMod 2}
    (affine : AffineLabels T linear) (unique : UniqueReadout T k)
    (represented : Index ↪ (Input s → Prop)) (setting : Index → Program S)
    (realizes : ∀ i x, Accepts T k (setting i) x ↔ represented i x)
    (x₀ : Input s) (common : ∀ i, represented i x₀) :
    Fintype.card Index ≤ 2 ^ (Fintype.card K - k - 1) := by
  let r := Fintype.card K - k - 1
  let d := S.card - r
  have h := affine_coset_bound T cover hk affine unique represented setting realizes x₀ common
  change Fintype.card Index * Fintype.card K ^ d ≤ 2 ^ S.card at h
  have hq : 2 ≤ Fintype.card K := Fintype.one_lt_card
  have hp : (2 : ℕ) ^ d ≤ Fintype.card K ^ d := Nat.pow_le_pow_left hq d
  have hb : S.card ≤ r + d := by dsimp [d]; omega
  apply Nat.le_of_mul_le_mul_right (c := 2 ^ d) _ (pow_pos (by decide) _)
  calc
    _ ≤ Fintype.card Index * Fintype.card K ^ d := Nat.mul_le_mul_left _ hp
    _ ≤ 2 ^ S.card := h
    _ ≤ 2 ^ (r + d) := Nat.pow_le_pow_right (by decide) hb
    _ = 2 ^ r * 2 ^ d := pow_add _ _ _

#print axioms card_vanishing
#print axioms covering_switch_bound
#print axioms affineLabels_of_offset
#print axioms affine_shift_accepts_iff
#print axioms linearShift_injective
#print axioms affine_coset_bound
#print axioms affine_switch_bound

end
end DG285.ProgramCost
