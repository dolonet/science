import Grid.LossWindowFailures

/-! Windows on a line attaining quadratic order. At each step the new
endpoints are five times as far from zero as the previous outer pair. -/
namespace Grid.SharpLine
open Finset

def anchor : Anchor ℤ where
  loc U := if h : U.Nonempty then U.min' h else 0
  move U hu v := by
    have hv := (nonempty_shift (v:=v)).mpr hu
    dsimp only
    rw [dif_pos hv,dif_pos hu]
    refine le_antisymm (min'_le _ _ (shifted (min'_mem _ _) _)) ?_
    apply le_min'
    intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    exact add_le_add_right (min'_le U a ha) _

def signed : ℕ → Finset ℤ
  | 0 => ∅
  | m+1 => insert (5^m) (insert (-(5^m)) (signed m))

theorem signed_mem {m : ℕ} {a : ℤ} :
    a ∈ signed m ↔ ∃ j < m, a = 5^j ∨ a = -(5^j) := by
  induction m with
  | zero => simp [signed]
  | succ m ih =>
    rw [signed,mem_insert,mem_insert,ih]
    constructor
    · rintro (rfl|rfl|⟨j,hj,h⟩)
      · exact ⟨m,by omega,Or.inl rfl⟩
      · exact ⟨m,by omega,Or.inr rfl⟩
      · exact ⟨j,by omega,h⟩
    · rintro ⟨j,hj,h⟩
      by_cases he : j = m
      · subst j; tauto
      · exact Or.inr (Or.inr ⟨j,by omega,h⟩)

theorem signed_neg {m : ℕ} {a : ℤ} (ha : a ∈ signed m) : -a ∈ signed m := by
  obtain ⟨j,hj,rfl|rfl⟩ := signed_mem.mp ha
  · exact signed_mem.mpr ⟨j,hj,Or.inr rfl⟩
  · exact signed_mem.mpr ⟨j,hj,Or.inl (neg_neg _)⟩

theorem signed_bound {a : ℤ} {m : ℕ} (ha : a ∈ signed m) :
    -(5^m) ≤ 5*a ∧ 5*a ≤ 5^m := by
  obtain ⟨j,hj,h⟩ := signed_mem.mp ha
  have hp := pow_le_pow_right (by norm_num : (1:ℤ) ≤ 5) (show j+1 ≤ m from hj)
  rw [pow_succ'] at hp
  have : 0 < (5:ℤ)^j := by positivity
  omega

theorem signed_size (m : ℕ) : (signed m).card = 2*m := by
  induction m with
  | zero => simp [signed]
  | succ m ih =>
    have hp : (0:ℤ) < 5^m := by positivity
    have hn : -(5^m) ∉ signed m := fun e => by have := signed_bound e; omega
    have ha : (5:ℤ)^m ∉ insert (-(5^m)) (signed m) := by
      intro h
      rcases mem_insert.mp h with h|h
      · omega
      · have := signed_bound h; omega
    rw [signed,card_insert_of_not_mem ha,card_insert_of_not_mem hn,ih]
    omega

private theorem signed_positive (m : ℕ) (z : ℤ) (hz : 0 < z) :
    overlap (signed m) z ≤ 2 := by
  induction m with
  | zero => simp [signed,overlap]
  | succ m ih =>
    by_cases small : 5*z ≤ 2*5^m
    · refine le_trans (card_le_card ?_) ih
      intro a ha
      obtain ⟨hx,hy⟩ := mem_inter.mp ha
      have hw := mem_shift.mp hy
      rw [signed,mem_insert,mem_insert] at hx hw
      have hp : (0:ℤ) < 5^m := by positivity
      have hb : ∀ t ∈ signed m, -(5^m) ≤ 5*t ∧ 5*t ≤ 5^m := fun _ h => signed_bound h
      refine mem_inter.mpr ⟨?_,mem_shift.mpr ?_⟩
      · by_contra ht
        have : a = 5^m ∨ a = -(5^m) := by tauto
        rcases hw with e|e|e
        · omega
        · omega
        · have := hb _ e; omega
      · by_contra ht
        have : a-z = 5^m ∨ a-z = -(5^m) := by tauto
        rcases hx with e|e|e
        · omega
        · omega
        · have := hb _ e; omega
    · refine le_trans (card_le_card ?_) (card_le_two (a:=(5:ℤ)^m) (b:=z-5^m))
      intro a ha
      obtain ⟨hx,hy⟩ := mem_inter.mp ha
      have hw := mem_shift.mp hy
      rw [signed,mem_insert,mem_insert] at hx hw
      rw [mem_insert,mem_singleton]
      have hp : (0:ℤ) < 5^m := by positivity
      rcases hx with h|h|h
      · exact Or.inl h
      · rcases hw with e|e|e
        · omega
        · omega
        · have := signed_bound e; omega
      · have := signed_bound h
        rcases hw with e|e|e
        · omega
        · omega
        · have := signed_bound e; omega

theorem signed_overlap (m : ℕ) (z : ℤ) (hz : z ≠ 0) : overlap (signed m) z ≤ 2 := by
  rcases lt_or_gt_of_ne hz with hl|hl
  · simpa only [overlap_neg] using signed_positive m (-z) (by omega)
  · exact signed_positive m z hl

end Grid.SharpLine
