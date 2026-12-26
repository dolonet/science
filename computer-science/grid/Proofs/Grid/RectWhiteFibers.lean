import Grid.RectWhiteAxis

namespace Grid.White
open Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {n : ι → ℤ} {B T : Finset (ι → ℤ)} {i : ι}

private theorem nonempty_mask (h : Valid (screen n) ∅ B T) : B.Nonempty := by
  simpa using h.mask

private theorem position_bounds (h : Valid (screen n) ∅ B T) (hnorm : low B = 0)
    {v : ι → ℤ} (hv : v ∈ T) (i : ι) : 1 ≤ v i ∧ v i ≤ n i - high B i :=
  mem_screen.mp (normalized_white_positions h hnorm hv) i

/-- Each axis of the position set meets both extremal faces of its feasible box. -/
theorem white_faces (h : Valid (screen n) ∅ B T) (hnorm : low B = 0)
    (hi : Stable (screen n) B T) (i : ι) :
    (∃ v ∈ T, v i = 1) ∧ (∃ v ∈ T, v i = n i - high B i) := by
  constructor
  · obtain ⟨v, hv, he⟩ := (high_spec h.active i).1
    rcases white_forward h hnorm hi hv i with hm | ⟨w, hw, hw1, _⟩
    · have hmax := (high_spec h.active i).2 _ hm
      simp [step, he] at hmax
    · exact ⟨w, hw, hw1⟩
  · obtain ⟨v, hv, he⟩ := (low_spec h.active i).1
    rcases white_backward h hnorm hi hv i with hm | ⟨w, hw, hwp, _⟩
    · have hmin := (low_spec h.active i).2 _ hm
      simp [step, he] at hmin
    · exact ⟨w, hw, hwp⟩

/-- On a nonflat mask axis, the first positive layer is the period. Every
positive layer has a predecessor one period below. -/
theorem white_layers (h : Valid (screen n) ∅ B T) (hnorm : low B = 0)
    (hi : Stable (screen n) B T) (i : ι) (hflat : 0 < high B i) :
    (∃ b ∈ B, b i = n i - high B i) ∧
    (∀ b ∈ B, 0 < b i → n i - high B i ≤ b i) ∧
    (∀ b ∈ B, 0 < b i → ∃ c ∈ B, c i = b i - (n i - high B i)) := by
  let p := n i - high B i
  have hb := nonempty_mask h
  have hlo : ∀ b ∈ B, 0 ≤ b i := by
    simpa [hnorm] using (low_spec hb i).2
  obtain ⟨bmax, hbmax, hemax⟩ := (high_spec hb i).1
  let S := (B.image fun b => b i).filter (0 < ·)
  have hS : S.Nonempty := ⟨bmax i, mem_filter.mpr
    ⟨mem_image_of_mem _ hbmax, hemax.symm ▸ hflat⟩⟩
  let a := S.min' hS
  have ha : a ∈ S := min'_mem S hS
  obtain ⟨ham, hap⟩ := mem_filter.mp ha
  obtain ⟨b, hbB, hba⟩ := mem_image.mp ham
  have amin (x : ι → ℤ) (hx : x ∈ B) (hpos : 0 < x i) : a ≤ x i :=
    min'_le S _ (mem_filter.mpr ⟨mem_image_of_mem _ hx, hpos⟩)
  obtain ⟨v, hv, hvp⟩ := (white_faces h hnorm hi i).2
  rcases white_forward h hnorm hi hv i with hm | ⟨w, _, hw1, hmove⟩
  · have hbound := (position_bounds h hnorm hm i).2
    simp [step, hvp] at hbound
  have vpos := (position_bounds h hnorm hv i).1
  have layer (x : ι → ℤ) (hx : x ∈ B) (hpos : 0 < x i) :
      ∃ c ∈ B, c i = x i - p := by
    obtain ⟨c, hc, he⟩ := mem_image.mp (hmove x hx hpos)
    refine ⟨c, hc, ?_⟩
    have hc' := congrFun he i
    simp [step, hw1, hvp] at hc'
    dsimp [p]
    omega
  obtain ⟨c, hc, hca⟩ := layer b hbB (by omega)
  have cnonneg := hlo c hc
  have hzero : c i = 0 := by
    by_contra hn
    have cle := amin c hc (by omega)
    dsimp [p] at hca
    omega
  have haeq : a = p := by omega
  exact ⟨⟨b, hbB, hba.trans haeq⟩,
    fun x hx hpos => by simpa [haeq, p] using amin x hx hpos, layer⟩

/-- Every layer is a multiple of the corresponding feasible width. -/
theorem white_layer_dvd (h : Valid (screen n) ∅ B T) (hnorm : low B = 0)
    (hi : Stable (screen n) B T) (i : ι) :
    ∀ b ∈ B, (n i - high B i) ∣ b i := by
  let p := n i - high B i
  have hb := nonempty_mask h
  have hlo : ∀ b ∈ B, 0 ≤ b i := by
    simpa [hnorm] using (low_spec hb i).2
  obtain ⟨v, hv⟩ := h.active
  have hp : 1 ≤ p := by
    have := position_bounds h hnorm hv i
    dsimp [p]
    omega
  by_cases hflat : 0 < high B i
  · have lower := (white_layers h hnorm hi i hflat).2.2
    have layers (m : ℕ) (b : ι → ℤ) (hbB : b ∈ B) (hm : (b i).toNat = m) : p ∣ b i := by
      induction m using Nat.strong_induction_on generalizing b with
      | h m ih =>
        by_cases hpos : 0 < b i
        · obtain ⟨c, hc, hci⟩ := lower b hbB hpos
          have hlt : (c i).toNat < m := by
            rw [← hm, Int.lt_toNat, Int.toNat_of_nonneg (hlo c hc)]
            change c i = b i - p at hci
            omega
          have hd := ih (c i).toNat hlt c hc rfl
          have he : b i = c i + p := by
            change c i = b i - p at hci
            omega
          rw [he]
          exact dvd_add hd (dvd_refl p)
        · have hz : b i = 0 := by have := hlo b hbB; omega
          rw [hz]
          exact dvd_zero _
    exact fun b hB => layers (b i).toNat b hB rfl
  · intro b hbB
    have hz : b i = 0 := by
      have := hlo b hbB
      have := (high_spec hb i).2 b hbB
      omega
    rw [hz]
    exact dvd_zero _

theorem white_period_dvd (h : Valid (screen n) ∅ B T) (hnorm : low B = 0)
    (hi : Stable (screen n) B T) (i : ι) : (n i - high B i) ∣ n i := by
  obtain ⟨b, hb, he⟩ := (high_spec (nonempty_mask h) i).1
  have hd := white_layer_dvd h hnorm hi i b hb
  rw [he] at hd
  calc
    (n i - high B i) ∣ high B i + (n i - high B i) := dvd_add hd (dvd_refl _)
    _ = n i := by omega

/-- On a nonflat mask axis every existing position can be advanced by one
unless it already has the maximum coordinate. -/
theorem white_forward_inside (h : Valid (screen n) ∅ B T) (hnorm : low B = 0)
    (hi : Stable (screen n) B T) {v : ι → ℤ} (hv : v ∈ T) (i : ι)
    (hflat : 0 < high B i) (hupper : v i < n i - high B i) :
    v + step i ∈ T := by
  rcases white_forward h hnorm hi hv i with hm | ⟨w, _, hw1, hmove⟩
  · exact hm
  obtain ⟨⟨b, hb, hbp⟩, hmin, _⟩ := white_layers h hnorm hi i hflat
  have hv1 := (position_bounds h hnorm hv i).1
  obtain ⟨c, hc, heq⟩ := mem_image.mp (hmove b hb (by omega))
  have he := congrFun heq i
  simp [step, hw1, hbp] at he
  have hcpos : 0 < c i := by omega
  have hcp := hmin c hc hcpos
  omega

/-- On a nonflat mask axis every existing position can be moved back by one
unless it already has the minimum coordinate. -/
theorem white_backward_inside (h : Valid (screen n) ∅ B T) (hnorm : low B = 0)
    (hi : Stable (screen n) B T) {v : ι → ℤ} (hv : v ∈ T) (i : ι)
    (hflat : 0 < high B i) (hlower : 1 < v i) :
    v + (-step i) ∈ T := by
  rcases white_backward h hnorm hi hv i with hm | ⟨w, _, hwp, hmove⟩
  · exact hm
  have lower := (white_layers h hnorm hi i hflat).2.2
  obtain ⟨b, hb, hbmax⟩ := (high_spec (nonempty_mask h) i).1
  obtain ⟨a, ha, hap⟩ := lower b hb (by omega)
  have hvp := (position_bounds h hnorm hv i).2
  obtain ⟨c, hc, hceq⟩ := mem_image.mp (hmove a ha (by omega))
  have he := congrFun hceq i
  simp [step, hwp] at he
  have divides := dvd_sub (white_layer_dvd h hnorm hi i b hb)
    (white_layer_dvd h hnorm hi i c hc)
  have small : 0 < b i - c i := by omega
  have hle := Int.le_of_dvd small divides
  omega

/-- A nonempty position fibre perpendicular to the indicated face is full. -/
theorem white_single_axis (h : Valid (screen n) ∅ B T) (hnorm : low B = 0)
    (hi : Stable (screen n) B T) {v w : ι → ℤ} (hv : v ∈ T) (i : ι)
    (hflat : 0 < high B i) (hlower : 1 ≤ w i) (hupper : w i ≤ n i - high B i)
    (heq : ∀ j, j ≠ i → w j = v j) : w ∈ T := by
  let f (k : ℤ) := fun j => if j = i then k else v j
  have f_i (k : ℤ) : f k i = k := by simp [f]
  have fv : f (v i) = v := by
    funext j
    by_cases hj : j = i
    · simp [f, hj]
    · simp [f, hj]
  have fw : f (w i) = w := by
    funext j
    by_cases hj : j = i
    · simp [f, hj]
    · simp [f, hj, heq j hj]
  have fnext (k : ℤ) : f k + step i = f (k + 1) := by
    funext j
    by_cases hj : j = i <;> simp [f, step, hj]
  have fprev (k : ℤ) : f k + (-step i) = f (k - 1) := by
    funext j
    by_cases hj : j = i <;> simp [f, step, hj, sub_eq_add_neg]
  rw [← fw]
  by_cases hvw : v i ≤ w i
  · have reach := Int.le_induction
      (P := fun k => k ≤ n i - high B i → f k ∈ T) (m := v i)
      (fun _ => fv.symm ▸ hv) (fun k _ ih hk => by
        have before := ih (by omega)
        have move := white_forward_inside h hnorm hi before i hflat (by rw [f_i]; omega)
        rwa [fnext] at move) (w i) hvw
    exact reach hupper
  · have reach := Int.le_induction
      (P := fun k => 1 ≤ v i - k → f (v i - k) ∈ T) (m := 0)
      (fun _ => by simpa [fv] using hv) (fun k _ ih hk => by
        have before := ih (by omega)
        have move := white_backward_inside h hnorm hi before i hflat (by rw [f_i]; omega)
        rw [fprev] at move
        have he : v i - (k + 1) = v i - k - 1 := by omega
        rwa [he]) (v i - w i) (by omega)
    have he : v i - (v i - w i) = w i := by omega
    change (1 ≤ v i - (v i - w i) → f (v i - (v i - w i)) ∈ T) at reach
    rw [he] at reach
    exact reach hlower

/-- Two feasible shifts agreeing on the flat mask axes have the same allowed status. -/
theorem white_saturation (h : Valid (screen n) ∅ B T) (hnorm : low B = 0)
    (hi : Stable (screen n) B T) {v w : ι → ℤ} (hv : v ∈ T)
    (hw : w ∈ screen (n - high B))
    (hflat : ∀ i, (n - high B) i = n i → w i = v i) : w ∈ T := by
  classical
  let move (S : Finset ι) := fun j => if j ∈ S then w j else v j
  have reach (S : Finset ι) : move S ∈ T := by
    induction S using Finset.induction_on with
    | empty => simpa [move] using hv
    | @insert i S hS ih =>
      have here : move (insert i S) i = w i := by simp [move]
      have before : move S i = v i := by simp [move, hS]
      have elsewhere (j : ι) (hj : j ≠ i) : move (insert i S) j = move S j := by
        simp [move, hj]
      by_cases hp : 0 < high B i
      · have bounds := mem_screen.mp hw i
        refine white_single_axis h hnorm hi ih i hp ?_ ?_ elsewhere
        · rw [here]
          exact bounds.1
        · rw [here]
          exact bounds.2
      · have hn0 : 0 ≤ high B i := by
          obtain ⟨b, hb, he⟩ := (low_spec (nonempty_mask h) i).1
          have hhi := (high_spec (nonempty_mask h) i).2 b hb
          rw [hnorm] at he
          simpa [he] using hhi
        have he : (n - high B) i = n i := by
          change n i - high B i = n i
          omega
        have same : move (insert i S) = move S := by
          funext j
          by_cases hj : j = i
          · rw [hj, here, before, hflat i he]
          · exact elsewhere j hj
        exact same.symm ▸ ih
  simpa [move] using reach univ

end Grid.White
