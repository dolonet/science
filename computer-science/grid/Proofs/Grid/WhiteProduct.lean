import Grid.WhiteLemma

/-! The converse in Theorem 7. A fitting start selects a residue class on
each periodic axis. A displacement on a remaining axis leaves an entire
face vacant. The proof treats an arbitrary displacement in a single step. -/
namespace Grid.White
open Finset
variable {d : ℕ} {n p v w x : Fin d → ℤ} {T B : Finset (Fin d → ℤ)}

def productMask (n p : Fin d → ℤ) :=
  (rect 0 (n-p)).filter (fun x => ∀ i, p i ∣ x i)

theorem mem_productMask :
    x ∈ productMask n p ↔ ∀ i, 0 ≤ x i ∧ x i ≤ n i - p i ∧ p i ∣ x i := by
  simp only [productMask,mem_filter,mem_rect,Pi.zero_apply,Pi.sub_apply]
  exact ⟨fun h i => ⟨(h.1 i).1,(h.1 i).2,h.2 i⟩,
    fun h => ⟨fun i => ⟨(h i).1,(h i).2.1⟩,fun i => (h i).2.2⟩⟩

structure ProductStarts (n p : Fin d → ℤ) (T : Finset (Fin d → ℤ)) : Prop where
  positive : ∀ i, 1 ≤ p i
  divides : ∀ i, p i ∣ n i
  active : T.Nonempty
  bounded : T ⊆ screen p
  faces : ∀ i, p i = n i → (∃ v ∈ T, v i = 1) ∧ ∃ v ∈ T, v i = n i
  fibres : ∀ v ∈ T, ∀ w ∈ screen p, (∀ i, p i = n i → w i = v i) → w ∈ T

theorem product_valid (hn : ∀ i, 1 ≤ n i) (h : ProductStarts n p T) :
    Valid (screen n) ∅ (productMask n p) T := by
  refine ⟨by simp,⟨0,mem_union_right _ (mem_productMask.mpr ?_)⟩,h.active,?_⟩
  · intro i
    have := Int.le_of_dvd (show 0 < n i by have := hn i; omega) (h.divides i)
    simp only [Pi.zero_apply]
    exact ⟨le_rfl,by omega,dvd_zero _⟩
  · intro v hv x hx
    rw [empty_union] at hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    apply mem_screen.mpr
    intro i
    have := mem_screen.mp (h.bounded hv) i
    obtain ⟨l,u,_⟩ := mem_productMask.mp ha i
    simp only [Pi.add_apply]
    omega

private theorem residue {a b k m : ℤ} (hm : k ∣ m) (ha : 1 ≤ a ∧ a ≤ m)
    (hb : 1 ≤ b ∧ b ≤ k) (hd : k ∣ a - b) :
    0 ≤ a - b ∧ a - b ≤ m - k ∧ k ∣ a - b := by
  refine ⟨?_,?_,hd⟩
  · by_contra ht
    have h := Int.le_of_dvd (show 0 < -(a-b) by omega) (dvd_neg.mpr hd)
    omega
  · have := Int.le_of_dvd (show 0 < m-(a-b) by omega) (dvd_sub hm hd)
    omega

private theorem residue_start (a k : ℤ) (hk : 1 ≤ k) :
    1 ≤ (a-1)%k+1 ∧ (a-1)%k+1 ≤ k ∧ k ∣ a-((a-1)%k+1) := by
  have h₁ := Int.emod_nonneg (a-1) (show k ≠ 0 by omega)
  have h₂ := Int.emod_lt_of_pos (a-1) (show k > 0 by omega)
  refine ⟨by omega,by omega,(a-1)/k,?_⟩
  have := Int.ediv_add_emod (a-1) k
  omega

theorem product_stable (h : ProductStarts n p T) :
    Stable (screen n) (productMask n p) T := by
  intro E he z hz
  obtain ⟨hs,v,hv,_,hd⟩ := mem_table.mp he
  apply mem_table.mpr
  refine ⟨hz,?_⟩
  by_cases moved : ∃ i, p i = n i ∧ z i ≠ 0
  · obtain ⟨i,hi,hz₀⟩ := moved
    obtain ⟨⟨a,ha,ea⟩,⟨b,hb,eb⟩⟩ := h.faces i hi
    have witness : ∃ w ∈ T, (0 < z i ∧ w i = 1) ∨ (z i < 0 ∧ w i = n i) := by
      rcases lt_or_gt_of_ne hz₀ with hl|hl
      · exact ⟨b,hb,Or.inr ⟨hl,eb⟩⟩
      · exact ⟨a,ha,Or.inl ⟨hl,ea⟩⟩
    obtain ⟨w,hw,ew⟩ := witness
    refine ⟨w,hw,by simp,disjoint_left.mpr ?_⟩
    intro x hx hm
    obtain ⟨l,u,_⟩ := mem_productMask.mp (mem_shift.mp hx) i
    have ly := mem_screen.mp (hs (mem_shift.mp hm)) i
    simp only [Pi.sub_apply] at l u ly
    omega
  · let w := fun i => (v i + z i - 1) % p i + 1
    have res := fun i => residue_start (v i + z i) (p i) (h.positive i)
    have hw : w ∈ screen p := mem_screen.mpr fun i => ⟨(res i).1,(res i).2.1⟩
    have ht : w ∈ T := by
      apply h.fibres v hv w hw
      intro i hi
      have ez : z i = 0 := by by_contra hh; exact moved ⟨i,hi,hh⟩
      have := mem_screen.mp (h.bounded hv) i
      dsimp only [w]
      rw [ez,add_zero,Int.emod_eq_of_lt (by omega) (by omega)]
      omega
    refine ⟨w,ht,by simp,disjoint_left.mpr ?_⟩
    intro x hx hm
    have hy := mem_shift.mp hm
    apply disjoint_left.mp hd _ hy
    apply mem_shift.mpr
    apply mem_productMask.mpr
    intro i
    apply residue (h.divides i) (mem_screen.mp (hs hy) i) (mem_screen.mp (h.bounded hv) i)
    have da := (mem_productMask.mp (mem_shift.mp hx) i).2.2
    have db : p i ∣ v i + z i - w i := (res i).2.2
    simp only [Pi.sub_apply] at da ⊢
    rw [show x i - z i - v i = x i - w i - (v i + z i - w i) by omega]
    exact dvd_sub da db

theorem mask_of_starts (hn : ∀ i, 1 ≤ n i) (h : ProductStarts n p T)
    (valid : Valid (screen n) ∅ B T) (hi : Stable (screen n) B T) :
    B = productMask n p :=
  (lattice valid hi).2 _ (product_valid hn h) (product_stable h)

end Grid.White
