import OrderedProducts
import DigitLabels
import ConjugateFactors

/-! In the nonsplit case the Frobenius exchanges the two roots and the two
factors in each conjugate pair. One ternary digit determines both exponents. -/

open Polynomial DG285.Sign DG285.SignedRecovery Multiplicative
open scoped BigOperators

namespace Andreev.Digits

def pairedDigit {I : Type*} (c : I → Fin 3) : I × Bool → Fin 3
  | (i, false) => c i
  | (i, true) => ⟨2 - (c i).val, lt_of_le_of_lt (Nat.sub_le _ _) (by decide)⟩

private def flip {I : Type*} : I × Bool ≃ I × Bool :=
  (Equiv.refl I).prodCongr
    { toFun := Bool.not, invFun := Bool.not
      left_inv := Bool.not_not, right_inv := Bool.not_not }

private theorem pairedDigit_complement {I : Type*} (c : I → Fin 3) (j : I × Bool) :
    (pairedDigit c j).val + (pairedDigit c (flip j)).val = 2 := by
  rcases j with ⟨i, b⟩
  have hi := (c i).isLt
  cases b
  · change (c i).val + (2 - (c i).val) = 2
    omega
  · change (2 - (c i).val) + (c i).val = 2
    omega

variable {E T : Type*} [Field E] [Fintype T]
variable {y : T → E} {e : T} {V : Submodule (ZMod 3) (T → ZMod 3)}
variable {χ : Eˣ →* Multiplicative (ZMod 3)}
variable (B : Andreev.CubicFiber.FactorBasis y e V χ) (σ : E →+* E)
variable [Fintype E] {q : ℕ}
variable (hE : Fintype.card E = q ^ 2) (hσ : ∀ x, σ x = x ^ q)
variable (hy : ∀ t, σ (y t) = y t)
variable (g : Eˣ) (hg : σ (g : E) = (↑(g⁻¹) : E))

private noncomputable def pairedProduct (c : Fin B.n → Fin 3) :
    OrderedProducts (B.conjugateProduct σ) (y e) g σ True where
  p := plus (B.conjugateFactor σ) g (pairedDigit c)
  m := minus (B.conjugateFactor σ) g (pairedDigit c)
  product := (pair (B.conjugateFactor σ) g (pairedDigit c)).prod_eq
  first := (anchors _ _ _ (B.conjugateFactor_anchor σ (hy e))).1
  second := (anchors _ _ _ (B.conjugateFactor_anchor σ (hy e))).2
  swap _ := conjugate _ _ _ σ flip (B.conjugateFactor_map σ hE hσ) hg
    (pairedDigit_complement c)

private theorem pairedProduct_unique (hq : q % 3 = 2)
    (P : OrderedProducts (B.conjugateProduct σ) (y e) g σ True) :
    ∃! c : Fin B.n → Fin 3, pairedProduct B σ hE hσ hy g hg c = P := by
  let H := B.conjugateFactor σ
  let r : Roots (∏ j, H j) (P.p + P.m) :=
    { first := P.p, second := P.m, sum_eq := rfl, prod_eq := P.product }
  have hirr := B.conjugateFactor_irreducible σ hE hσ
  have hsep (i j : Fin B.n × Bool) (hne : i ≠ j) : ¬ Associated (H i) (H j) :=
    fun ha => hne (B.conjugateFactor_separate σ hE hσ hq hy ha)
  obtain ⟨d, hd, hu⟩ := anchored_root_exponents H hirr hsep (y e)
    (B.conjugateFactor_anchor σ (hy e)) g r P.first
  have hcomp := anchored_conjugate_exponents H hirr hsep σ flip
    (B.conjugateFactor_map σ hE hσ) g hg r (P.swap trivial) d hd.1
  let c : Fin B.n → Fin 3 := fun i => d (i, false)
  have hc : pairedDigit c = d := by
    funext j
    rcases j with ⟨i, b⟩
    cases b
    · rfl
    · apply Fin.ext
      change 2 - (d (i, false)).val = (d (i, true)).val
      have hh := hcomp (i, true)
      change (d (i, true)).val + (d (i, false)).val = 2 at hh
      omega
  refine ⟨c, ?_, ?_⟩
  · apply OrderedProducts.ext
    · change plus H g (pairedDigit c) = r.first
      rw [hc]
      exact hd.1.symm
    · change minus H g (pairedDigit c) = r.second
      rw [hc]
      exact hd.2.symm
  · intro a ha
    have hda : pairedDigit a = d := hu (pairedDigit a) ⟨
      (congrArg OrderedProducts.p ha).symm, (congrArg OrderedProducts.m ha).symm⟩
    exact funext fun i => congrFun hda (i, false)

private theorem pairedProduct_degree
    (P : OrderedProducts (B.conjugateProduct σ) (y e) g σ True) :
    (P.p + P.m).natDegree ≤ 6 * B.n := by
  have hp : P.p ≠ 0 := by
    intro hz
    exact g.ne_zero (by simpa [hz] using P.first.symm)
  have hm : P.m ≠ 0 := by
    intro hz
    exact (g⁻¹).ne_zero (by simpa [hz] using P.second.symm)
  have heq : P.p.natDegree = P.m.natDegree := by
    rw [← P.swap trivial, natDegree_map]
  have hprod := congrArg natDegree P.product
  rw [natDegree_mul hp hm, natDegree_pow, B.conjugateProduct_natDegree σ hE hσ] at hprod
  have hdeg : P.p.natDegree = 6 * B.n := by omega
  exact (natDegree_add_le _ _).trans (max_le hdeg.le (heq ▸ hdeg.le))

private theorem pairedProduct_reads (hq : q % 3 = 2)
    (c : Fin B.n → Fin 3) (t : T) :
    Reads χ (pairedProduct B σ hE hσ hy g hg c).p (B.conjugateProduct σ) (y t)
      (toAdd (χ g) + ∑ i, (1 - ((c i).val : ZMod 3)) * toAdd (χ (B.val i t))) := by
  let v : Fin B.n × Bool → Eˣ
    | (i, false) => B.val i t
    | (i, true) => B.val i t ^ q
  have hv : ∀ j, (v j : E) = (B.conjugateFactor σ j).eval (y t) := by
    rintro ⟨i, b⟩
    cases b
    · exact B.eval i t
    · change ((B.val i t ^ q : Eˣ) : E) = ((B.H i).map σ).eval (y t)
      rw [eval_map, ← hy t, eval₂_hom, ← B.eval, hσ, Units.val_pow_eq_pow_val]
  have hc (i : Fin B.n) :
      (pairedDigit c (i, true)).val + (pairedDigit c (i, false)).val = 2 :=
    pairedDigit_complement c (i, true)
  have hl := conjugate_label_sum χ v (pairedDigit c) hq (fun _ => rfl) hc
  change _ = ∑ i, (1 - ((c i).val : ZMod 3)) * toAdd (χ (B.val i t)) at hl
  obtain ⟨w, hw, hwlabel⟩ := exists_plus_div_label χ g _ _ v hv (pairedDigit c)
  exact ⟨w, hw, hwlabel.trans (congrArg (toAdd (χ g) + ·) hl)⟩

/-- The equivalence realizes the trace as the sum of the two products
with complementary ternary exponents. -/
theorem exact_paired_products (hq : q % 3 = 2) :
    ∃ F : (Fin B.n → Fin 3) ≃ OrderedProducts (B.conjugateProduct σ) (y e) g σ True,
      (∀ c, (F c).p + (F c).m =
        plus (B.conjugateFactor σ) g (pairedDigit c) +
          minus (B.conjugateFactor σ) g (pairedDigit c)) ∧
      ∀ c, ((F c).p + (F c).m).natDegree ≤ 6 * B.n ∧
        ∀ t, Reads χ (F c).p (B.conjugateProduct σ) (y t)
          (toAdd (χ g) + ∑ i, (1 - ((c i).val : ZMod 3)) * toAdd (χ (B.val i t))) := by
  let f := pairedProduct B σ hE hσ hy g hg
  have hf (P) : ∃! c, f c = P := pairedProduct_unique B σ hE hσ hy g hg hq P
  have hbij : Function.Bijective f := by
    constructor
    · intro a b hab
      obtain ⟨d, _, hd⟩ := hf (f b)
      exact (hd a hab).trans (hd b rfl).symm
    · intro P
      obtain ⟨c, hc, _⟩ := hf P
      exact ⟨c, hc⟩
  refine ⟨Equiv.ofBijective f hbij, fun _ => rfl, fun c => ⟨?_, ?_⟩⟩
  · exact pairedProduct_degree B σ hE hσ g (f c)
  · exact pairedProduct_reads B σ hE hσ hy g hg hq c

/-- Ordered factors of the fixed nonsplit product are equivalent to ternary
assignments. The trace has the degree of the fixed product as an upper bound,
and the quotient reads the pin label plus the centered representative digits. -/
theorem exists_paired_products (hq : q % 3 = 2) :
    ∃ F : (Fin B.n → Fin 3) ≃ OrderedProducts (B.conjugateProduct σ) (y e) g σ True,
      ∀ c, ((F c).p + (F c).m).natDegree ≤ 6 * B.n ∧
        ∀ t, Reads χ (F c).p (B.conjugateProduct σ) (y t)
          (toAdd (χ g) + ∑ i, (1 - ((c i).val : ZMod 3)) * toAdd (χ (B.val i t))) := by
  obtain ⟨F, _, hF⟩ := exact_paired_products B σ hE hσ hy g hg hq
  exact ⟨F, hF⟩

#print axioms pairedDigit
#print axioms exact_paired_products
#print axioms exists_paired_products

end Andreev.Digits
