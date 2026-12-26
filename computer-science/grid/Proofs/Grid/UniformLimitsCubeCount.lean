import Grid.UniformLimitsTallRates
import Grid.CubeLimits

/-! The subleading mass on binary cubes. Separate the unit template, boxes
with one shortened side, and boxes with at least two shortened sides. -/
namespace Grid.Cube
open Finset Estimates
variable {d : ℕ} {h : Fin (d+1) → ℤ}

private theorem nonsimple_conditions (hh : h ∈ nonsimpleBoxes (side d)) :
    h ∈ screen (side d) ∧ h ≠ side d ∧ ∀ i, h ≠ shorten (side d) i := by
  obtain ⟨hh,he⟩ := mem_sdiff.mp hh
  obtain ⟨hn,hs⟩ := mem_erase.mp hh
  exact ⟨hs,hn,fun i hi => he (mem_image.mpr ⟨i,mem_univ i,hi.symm⟩)⟩

theorem nonsimple_volume (hh : h ∈ nonsimpleBoxes (side d)) : volume h ≤ width d/2 := by
  obtain ⟨hh,hne,hshort⟩ := nonsimple_conditions hh
  have he := double_loss (n:=side d) (positive d) 0 (fun _ => le_rfl) hh hne hshort
  change exponent 2 (area (side d) 0) ≤ volume (side d) - volume h at he
  rw [area_eq,size,exponent] at he
  have hp := width_pos d
  omega

private theorem unit_in_nonsimple (hd : 1 ≤ d) : 1 ∈ nonsimpleBoxes (side d) := by
  apply mem_sdiff.mpr
  refine ⟨mem_erase.mpr ⟨?_,unit d⟩,?_⟩
  · intro he
    have e : (1:ℤ) = 2 := congrFun he 0
    omega
  · intro hm
    obtain ⟨i,_,he⟩ := mem_image.mp hm
    have ⟨j,hji⟩ : ∃ j : Fin (d+1), j ≠ i := by
      by_cases hi : i = 0
      · exact ⟨⟨1,by omega⟩,by simp [hi,Fin.ext_iff]⟩
      · exact ⟨0,Ne.symm hi⟩
    have eq := congrFun he j
    rw [shorten_ne (side d) hji] at eq
    change (2:ℤ) = 1 at eq
    omega

private theorem intermediate_term (hh : h ∈ nonsimpleBoxes (side d)) (he : h ≠ 1) :
    partialTerm (side d) h ≤ 36*(3/4:ℚ)^(width d/4)*mu (width d) := by
  let t := width d
  let B := volume h
  let P := places (side d) h
  let m := t/4
  have hh' := (nonsimple_conditions hh).1
  have hB := box_large hh' he
  have hP := (places_multiple hh').mpr (nonsimple_conditions hh).2.1
  change 2 ≤ B at hB
  change 1 < P at hP
  have hBP : B*P = 2*t := partition_size hh'
  have ht := width_pos d
  have hm : 4*m ≤ t := by dsimp [m]; omega
  have hterm : partialTerm (side d) h ≤ (3:ℚ)^B*2^P/3^(2*t) := by
    refine (term_bounds hh').2.trans_eq ?_
    change (2:ℚ)^P*(1/3:ℚ)^(volume (side d)-B) = _
    rw [← Longitudinal.power_ratio 3 (by norm_num) (Longitudinal.volume_le hh'),size]
    ring
  have heq : beta^t ≤ (3/4:ℚ)^m := by
    apply (pow_le_pow_of_le_one betaPos.le betaLt.le hm).trans
    rw [pow_mul]
    exact pow_le_pow_left (pow_nonneg betaPos.le _) (by norm_num [beta]) _
  by_cases hb₂ : B = 2
  · have hp : P = t := by rw [hb₂] at hBP; omega
    rw [hb₂,hp] at hterm
    have hf : (3:ℚ)^2*2^t/3^(2*t) = 9*beta^t*mu t := by
      rw [beta,mu,div_pow,div_pow,one_pow,show 2*t = t+t by omega,pow_add]
      ring
    rw [hf] at hterm
    calc
      _ ≤ 9 * (3/4:ℚ)^m * mu t := hterm.trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left heq (by norm_num))
          (by unfold mu; positivity))
      _ ≤ _ := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
          (by unfold mu; positivity)
  have hB₃ : 3 ≤ B := by omega
  have hP₃ : 3 ≤ P := by
    by_contra ht'
    have hP₂ : P = 2 := by omega
    have hv : B ≤ t/2 := nonsimple_volume hh
    have hB' : B = t := by rw [hP₂] at hBP; omega
    omega
  have hmid : 3*(B+P) ≤ 2*t+9 := by
    have hBq : (3:ℤ) ≤ B := by exact_mod_cast hB₃
    have hPq : (3:ℤ) ≤ P := by exact_mod_cast hP₃
    have hBPq : (B:ℤ)*P = 2*t := by exact_mod_cast hBP
    have heq : 3*((B:ℤ)+P) ≤ 2*t+9 := by
      nlinarith only [hBPq,mul_nonneg (sub_nonneg.mpr hBq) (sub_nonneg.mpr hPq)]
    exact_mod_cast heq
  have hs : B+P+m ≤ t+3 := by omega
  have hp : (3:ℚ)^(B+P) ≤ 27*3^t*mu m := by
    rw [mu,div_pow,one_pow,← mul_div_assoc,mul_one,le_div_iff (by positivity),← pow_add]
    calc
      _ ≤ (3:ℚ)^(t+3) := pow_le_pow_right (by norm_num) hs
      _ = _ := by rw [pow_add]; norm_num; ring
  have hother : (3:ℚ)^B*2^P/3^(2*t) ≤ 27*mu t*mu m := by
    have hmul := (mul_le_mul_of_nonneg_left
      (pow_le_pow_left (by norm_num : (0:ℚ) ≤ 2) (by norm_num : (2:ℚ) ≤ 3) P)
      (by positivity : 0 ≤ (3:ℚ)^B))
    rw [← pow_add] at hmul
    refine (div_le_div_of_nonneg_right (hmul.trans hp) (by positivity)).trans_eq ?_
    simp only [mu,div_pow,one_pow]
    rw [show 2*t=t+t by omega,pow_add]
    field_simp
    ring
  refine (hterm.trans hother).trans ?_
  have hpow : mu m ≤ (3/4:ℚ)^m :=
    pow_le_pow_left (by norm_num) (by norm_num) _
  calc
    _ ≤ 27*mu t*(3/4:ℚ)^m := mul_le_mul_of_nonneg_left hpow (by unfold mu; positivity)
    _ = 27*(3/4:ℚ)^m*mu t := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num)
      (by positivity)) (by unfold mu; positivity)

theorem separate_cube_partial (hd : 1 ≤ d) :
    diff d =
      2*(∑ i, single (side d) i) + partialTerm (side d) 1 +
      ∑ h ∈ (nonsimpleBoxes (side d)).erase 1, partialTerm (side d) h := by
  let r := (screen (side d)).erase (side d)
  let s := univ.image (shorten (side d))
  let f := partialTerm (side d)
  have hs : s ⊆ r := by
    intro h hh
    obtain ⟨i,_,rfl⟩ := mem_image.mp hh
    refine mem_erase.mpr ⟨?_,(shorten_mem (positive d) i).mpr (by change (1:ℤ)<2; decide)⟩
    intro he
    have := congrFun he i
    rw [shorten_same] at this
    change (2:ℤ)-1=2 at this
    omega
  have hsum : (∑ h ∈ s, f h) = 2*∑ i, single (side d) i := by
    dsimp only [s]
    rw [sum_image (fun _ _ _ _ e => shorten_injective (side d) e),mul_sum]
    apply sum_congr rfl
    intro i _
    dsimp only [f,partialTerm,single]
    rw [shorten_places, if_pos (show (1:ℤ) < side d i by change (1:ℤ)<2; decide)]
    norm_num
    ring
  have hz : f (side d) = 0 := partialTerm_full _
  unfold diff c
  rw [show (counts (side d)).r-(counts (side d)).a = ∑ h ∈ screen (side d), f h from term_sum _,
    ← add_sum_erase _ _ (full d),hz,zero_add]
  change (∑ h ∈ r, f h) = _
  rw [← sum_sdiff (f:=f) hs,hsum]
  change (∑ h ∈ nonsimpleBoxes (side d), f h) + _ = _
  rw [← add_sum_erase _ _ (unit_in_nonsimple hd)]
  ring

def faceMain (d : ℕ) : ℚ := faceSum (area (side d)) (1/3)

theorem faceMain_eq (d : ℕ) : faceMain d = (d+1:ℚ)*mu (width d) := by
  simp [faceMain,faceSum,area_eq,mu,Finset.sum_const,nsmul_eq_mul]

theorem faceMain_pos (d : ℕ) : 0 < faceMain d := by rw [faceMain_eq]; unfold mu; positivity

theorem cube_middle_mass (d : ℕ) :
    0 ≤ (∑ h ∈ (nonsimpleBoxes (side d)).erase 1, partialTerm (side d) h) ∧
    (∑ h ∈ (nonsimpleBoxes (side d)).erase 1, partialTerm (side d) h) ≤
      18720*spanRate^(width d/4)*mu (width d) := by
  let s := (nonsimpleBoxes (side d)).erase 1
  let t := width d
  let m := t/4
  have hs : s ⊆ screen (side d) :=
    fun h hh => (nonsimple_conditions (mem_erase.mp hh).2).1
  have hc : (s.card:ℚ) ≤ (2:ℚ)*t := by
    have hh := card_le_card hs
    rw [screen_card,size] at hh
    exact_mod_cast hh
  refine ⟨sum_nonneg (fun h hh => (term_bounds (hs hh)).1),?_⟩
  calc
    _ ≤ (s.card:ℚ)*(36*(3/4:ℚ)^m*mu t) := by
      rw [← nsmul_eq_mul]
      exact sum_le_card_nsmul s _ _ (fun h hh =>
        intermediate_term (mem_erase.mp hh).2 (mem_erase.mp hh).1)
    _ ≤ (2:ℚ)*t*(36*(3/4:ℚ)^m*mu t) :=
      mul_le_mul_of_nonneg_right hc (by unfold mu; positivity)
    _ = 72*((t:ℚ)^1*(3/4:ℚ)^m)*mu t := by ring
    _ ≤ _ := by
      have hh := width_poly_rate 1 (by decide) t (by norm_num : (0:ℚ) ≤ 3/4) (by norm_num)
      have he := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hh (show (0:ℚ) ≤ 72 by norm_num))
        (show 0 ≤ mu t by unfold mu; positivity)
      dsimp only [m]
      norm_num [mul_assoc] at he ⊢
      linarith only [he]

end Grid.Cube
