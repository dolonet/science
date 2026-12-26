import Grid.Selection
import Grid.IsolationRow

/-! Sections 5.2 and 7.3. Charges for the row and dictionary examples. -/
namespace Grid
open Finset
namespace Approximation
variable {G : Type} [AddCommGroup G] [DecidableEq G] {X : Finset G}
variable {Y : Finset (Finset G)}

/-- Normalize the nonempty supports once and compare their keys pairwise.
For a stored gain array the last charge counts tests of positivity and
comparisons in the successive maximum scans. -/
noncomputable def plan (o : Anchor G) (X : Finset G) (Y : Finset (Finset G)) (r : ℕ) :=
  let keys := shapes o X
  let chosen := select (gain o X Y) r keys
  (Y.card - chosen.1.sum (gain o X Y),
   (subsets X).card + ((subsets X) ×ˢ (subsets X)).card + chosen.2)

theorem greedy (o : Anchor G) (hy : Y ⊆ X.powerset) (r : ℕ) :
    (plan o X Y r).2 ≤ 4*(2^X.card)^2 ∧
    (∃ D, D ⊆ subsets X ∧ D.card ≤ r ∧ errors X Y D = (plan o X Y r).1) ∧
    ∀ D, D ⊆ subsets X → D.card ≤ r → (plan o X Y r).1 ≤ errors X Y D := by
  obtain ⟨hp,hc⟩ := select_spec (gain o X Y) r (shapes o X)
  refine ⟨?_,budgetAttained hy hp,fun D hd hr => budgetBound hy hp hd hr⟩
  have he : (shapes o X).card ≤ (subsets X).card := card_image_le
  have h : (subsets X).card ≤ 2^X.card := by rw [card_subsets]; exact Nat.sub_le _ _
  have h₁ := Nat.pow_le_pow_left (he.trans h) 2
  have h₂ := Nat.pow_le_pow_left h 2
  have h₃ : 2^X.card ≤ (2^X.card)^2 :=
    by rw [pow_two]; exact Nat.le_mul_of_pos_right _ (pow_pos (by decide) _)
  dsimp only [plan]
  rw [card_product,← pow_two]
  omega

end Approximation

theorem no_constant (X : Finset G) [AddCommGroup G] [DecidableEq G] :
    X.powerset ∉ searches X := by
  intro h
  obtain ⟨A,B,T,hv,e⟩ := mem_searches.mp h
  have h₀ : ∅ ∈ table X A B T := by rw [← e]; simp
  have h₁ : X ∈ table X A B T := by rw [← e]; simp
  obtain ⟨_,v,_,ma,_⟩ := mem_table.mp h₀
  obtain ⟨_,u,hu,_,mb⟩ := mem_table.mp h₁
  obtain ⟨x,hx⟩ := hv.mask
  rcases mem_union.mp hx with ha|hb
  · exact not_mem_empty _ (ma (shifted ha v))
  · exact disjoint_left.mp mb (shifted hb u) (hv.white hu (shifted hb u))

open Longitudinal
theorem Row.empty_pattern {ι : Type} [Fintype ι] [DecidableEq ι] (i : ι) (N : ℕ) :
    (insert (screen (rod i N)).powerset (patches (rod i N))).card = 2^(N+2)-1 := by
  classical
  have hf : (screen (rod i N)).powerset ∉ patches (rod i N) := by
    intro h
    obtain ⟨A,B,T,hv,e,_⟩ := mem_full.mp (Classes.patches_sub _ h)
    exact no_constant _ (mem_searches.mpr ⟨_,_,_,hv,e⟩)
  rw [card_insert_of_not_mem hf,patches_count]
  have h : 2 ≤ 2^(N+2) :=
    Nat.le_trans (show 2 ≤ 2^1 from le_rfl) (Nat.pow_le_pow_right (by decide) (by omega))
  omega

end Grid
