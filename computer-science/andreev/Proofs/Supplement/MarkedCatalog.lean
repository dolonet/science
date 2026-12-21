import MarkedField
import MarkedFibers

namespace Andreev.Marked

open Andreev.Network Andreev.Routing

variable {V E I S : Type} [Fintype S] {G : S → Graph V E I} {m L Q : ℕ}

def Equivalent (H H' : Graph V E I) : Prop :=
  ∃ (f : V ≃ V) (g : E ≃ E), ∀ e,
    (f (H.src e) = H'.src (g e) ∧ f (H.dst e) = H'.dst (g e)) ∨
    (f (H.src e) = H'.dst (g e) ∧ f (H.dst e) = H'.src (g e))

/-- Multiplicity bound for an indexed family, allowing parallel edges. -/
def ClassBound (G : S → Graph V E I) (L : ℕ) : Prop :=
  ∀ i, ∀ (T : Type) [Fintype T] (f : T → S), Function.Injective f →
    (∀ x, Equivalent (G (f x)) (G i)) → Fintype.card T ≤ L

theorem ClassBound.restrict (h : ClassBound G L) {T : Type} (f : T → S)
    (inj : Function.Injective f) : ClassBound (G ∘ f) L := by
  intro i X _ g hg he
  exact h (f i) X (f ∘ g) (inj.comp hg) he

theorem fixed_parameter {K : Type} [Field K] [DecidableEq K] [Fintype K] {c : K}
    (h : ClassBound G L) (hc : c ≠ 0) (models : ∀ i, Nonempty (Model (G i) LEnd (REnd c) m)) :
    Fintype.card S ≤ (Fintype.card K + 1) * 3^(1+6*m) * L := by
  classical
  let M := fun i => Classical.choice (models i)
  let tag (i : S) : {μ // Sparse (touch c) m μ} :=
    ⟨(M i).mark, orbit_sparse hc (M i)⟩
  have b := sparse_card_le (touch c) 6 m (touch_card c)
  rw [Nat.card_eq_fintype_card, Fintype.card_option] at b
  refine le_trans (layers tag L ?_) (Nat.mul_le_mul_right L b)
  intro i T _ f hf he
  exact h i T f hf (fun x => (M (f x)).isomorphic (M i) (congrArg Subtype.val (he x)))

theorem fixed_order (h : ClassBound G L) {q : ℕ} (le : q ≤ Q)
    (models : ∀ i, AtOrder (G i) q m) :
    Fintype.card S ≤ Q * ((Q + 1) * 3^(1+6*m) * L) := by
  classical
  by_cases ne : Nonempty S
  · obtain ⟨K,k,d,fin,hq,_⟩ := models (Classical.choice ne)
    subst q
    choose c hc data using fun i => at_fixed_field (K := K) (models i)
    refine le_trans (layers c ((Q+1) * 3^(1+6*m) * L) ?_) (Nat.mul_le_mul_right _ le)
    intro i T _ f hf he
    have mod (x : T) : Nonempty (Model ((G ∘ f) x) LEnd (REnd (c i)) m) := by
      rw [← he x]
      exact data (f x)
    exact (fixed_parameter (h.restrict f hf) (hc i) mod).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.add_le_add_right le 1)))
  · letI : IsEmpty S := not_nonempty_iff.mp ne
    rw [Fintype.card_eq_zero]
    exact Nat.zero_le _

/-- Count all field orders, parameters and connected ternary words together. -/
theorem catalogue (h : ClassBound G L)
    (models : ∀ i, ∃ q, 0 < q ∧ q ≤ Q ∧ AtOrder (G i) q m) :
    Fintype.card S ≤ Q^2 * (Q+1) * 3^(1+6*m) * L := by
  classical
  choose q pos small place using models
  let tag (i : S) : Fin Q := ⟨q i - 1, by have := pos i; have := small i; omega⟩
  have b (i : S) (T : Type) [Fintype T] (f : T → S) (hf : Function.Injective f)
      (he : ∀ x, tag (f x) = tag i) :
      Fintype.card T ≤ Q * ((Q+1) * 3^(1+6*m) * L) := by
    apply fixed_order (h.restrict f hf) (small i)
    intro x
    have e : q (f x) - 1 = q i - 1 := congrArg Fin.val (he x)
    rw [show q i = q (f x) by have := pos (f x); have := pos i; omega]
    exact place (f x)
  simpa only [Fintype.card_fin, pow_two, Nat.mul_assoc] using layers tag _ b

#print axioms ClassBound.restrict
#print axioms fixed_parameter
#print axioms fixed_order
#print axioms catalogue

end Andreev.Marked
