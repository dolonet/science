import ChooseFactors
import PaddedTests
import OrbitTables

open Polynomial

namespace Andreev.Comparison

variable {K T : Type*} [Field K]
variable [DecidableEq K]

/-- At specified padding roots, restrict the padding equivalence to the
comparisons accepted by the given tests. -/
theorem exact_padding (x : T → K) (U Z : Finset K) (e : T) (b : ZMod 3)
    (V : Submodule (ZMod 3) (T → ZMod 3)) (k D : ℕ)
    (hUZ : Disjoint U Z) (hcap : k = Z.card + D) (hrows : ∀ t, x t ∈ U)
    (S : K → Set K) (read : T → K → Bool)
    (F : Pinned V e b ≃ {P : K[X] // Old U S D P})
    (hread : ∀ δ t, read t ((F δ).val.eval (x t)) = outcome (δ.val t))
    (A : T → Bool → Prop) :
    let readP : T → K → Bool := fun t y => read t (y / (rootProduct Z).eval (x t))
    ∃ R : {δ : Pinned V e b // ∀ t, A t (outcome (δ.val t))} ≃
      {P : K[X] // P.natDegree ≤ k ∧ ∀ z, P.eval z ∈ paddedRow U Z S z ∧
        ∀ t, x t = z → A t (readP t (P.eval z))},
      (∀ δ t, readP t ((R δ).val.eval (x t)) = outcome (δ.val.val t)) ∧
      (∀ δ, (R δ).val = rootProduct Z * (F δ.val).val) := by
  classical
  subst k
  let readP : T → K → Bool := fun t y => read t (y / (rootProduct Z).eval (x t))
  let G := F.trans (paddingEquiv U Z hUZ S D)
  have hreadP (δ : Pinned V e b) (t : T) :
      readP t ((G δ).val.eval (x t)) = outcome (δ.val t) := by
    have hn : (rootProduct Z).eval (x t) ≠ 0 := fun hz =>
      Finset.disjoint_left.mp hUZ (hrows t) ((eval_rootProduct_eq_zero_iff Z (x t)).mp hz)
    change read t (((rootProduct Z * (F δ).val).eval (x t)) /
      (rootProduct Z).eval (x t)) = outcome (δ.val t)
    rw [eval_mul, mul_div_cancel_left₀ _ hn]
    exact hread δ t
  let passes (P : K[X]) : Prop := ∀ z t, x t = z → A t (readP t (P.eval z))
  have hpasses (δ : Pinned V e b) :
      (∀ t, A t (outcome (δ.val t))) ↔ passes (G δ).val := by
    constructor
    · intro hδ z t ht
      rw [← ht, hreadP]
      exact hδ t
    · intro hP t
      simpa only [hreadP] using hP (x t) t rfl
  let R := Equiv.subtypeEquiv (p := fun δ => ∀ t, A t (outcome (δ.val t)))
    (q := fun P => passes P.val) G hpasses
  let flatten := Equiv.subtypeSubtypeEquivSubtypeInter (Padded U Z S (Z.card + D)) passes
  let E := Equiv.subtypeEquivRight (fun P : K[X] => show
      Padded U Z S (Z.card + D) P ∧ passes P ↔
        P.natDegree ≤ Z.card + D ∧ ∀ z, P.eval z ∈ paddedRow U Z S z ∧
          ∀ t, x t = z → A t (readP t (P.eval z)) from by
    constructor
    · rintro ⟨⟨hdeg, hrow⟩, htest⟩
      exact ⟨hdeg, fun z => ⟨hrow z, htest z⟩⟩
    · rintro ⟨hdeg, hrow⟩
      exact ⟨⟨hdeg, fun z => (hrow z).1⟩, fun z => (hrow z).2⟩)
  exact ⟨R.trans (flatten.trans E), ⟨fun δ t => hreadP δ.val t, fun _ => rfl⟩⟩

#print axioms exact_padding

end Andreev.Comparison
