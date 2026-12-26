import Grid.GreedyRunControlTape

/-! A fixed finite work alphabet is represented by blocks of a fixed
width. The blank symbol is all blank, every other symbol has a
single marked digit. The code works at both negative and positive
logical tape positions. -/
namespace Grid.GreedyRun.BlockCode
open ApproxRun Control
variable {Γ : Type} [g : FiniteCode Γ]

abbrev width (Γ : Type) [g : FiniteCode Γ] := g.count

theorem width_pos (b : Γ) : 0 < width Γ := (Nat.zero_le _).trans_lt (g.code b).isLt

def marker (b x : Γ) (j : Fin (width Γ)) : Mark :=
  if g.code x ≠ g.code b ∧ g.code x = j then .one else .blank

def recognize (old : Γ) (j : Fin (width Γ)) : Mark → Γ
  | .one => g.code.symm j
  | _ => old

theorem recognize_mark (b x : Γ) (j : Fin (width Γ)) :
    recognize (if (g.code x).val < j.val then x else b) j (marker b x j) =
      if (g.code x).val < j.val+1 then x else b := by
  by_cases hx : g.code x = g.code b
  · have he := g.code.injective hx
    subst x
    simp [marker,recognize]
  · by_cases hj : g.code x = j
    · have hlt : (g.code x).val < j.val+1 := by rw [hj]; exact Nat.lt_succ_self _
      have hm : marker b x j = .one := if_pos ⟨hx,hj⟩
      rw [hm,recognize,if_pos hlt,← hj,Equiv.symm_apply_apply]
    · have hJ : (g.code x).val ≠ j.val := fun h => hj (Fin.ext h)
      have he : (g.code x).val < j.val+1 ↔ (g.code x).val < j.val := by omega
      simp [marker,recognize,hx,hj,he]

def within (b : Γ) (i : ℤ) : Fin (width Γ) :=
  ⟨(i % (width Γ:ℤ)).toNat,by
    have h : 0 < (width Γ : ℤ) := Int.ofNat_lt.mpr (width_pos b)
    have he := Int.emod_lt_of_pos i h
    have ht := Int.toNat_of_nonneg (Int.emod_nonneg i (ne_of_gt h))
    omega⟩

@[simp] theorem within_cell (b : Γ) (j : Fin (width Γ)) : within b (j.val:ℤ) = j := by
  apply Fin.ext
  have h : (j.val:ℤ) < width Γ := Int.ofNat_lt.mpr j.isLt
  simp [within,Int.emod_eq_of_lt (by omega) h]

def profile (b : Γ) (f : ℤ → Γ) (i : ℤ) : Mark := marker b (f (i/(width Γ:ℤ))) (within b i)

@[simp] theorem profile_cell (b : Γ) (f : ℤ → Γ) (j : Fin (width Γ)) :
    profile b f j.val = marker b (f 0) j := by
  have h : (j.val:ℤ) < width Γ := Int.ofNat_lt.mpr j.isLt
  simp [profile,Int.ediv_eq_zero_of_lt (by omega) h]

@[simp] theorem profile_blank (b : Γ) (i : ℤ) : profile b (fun _ => b) i = .blank := by
  simp [profile,marker]

theorem profile_shift (b : Γ) (f : ℤ → Γ) (p i : ℤ) :
    profile b f (i+p*(width Γ:ℤ)) = profile b (fun e => f (e+p)) i := by
  have hw : (width Γ : ℤ) ≠ 0 := by have := width_pos b; omega
  simp [profile,within,Int.add_mul_ediv_right _ _ hw,Int.add_mul_emod_self]

def patch (b : Γ) (f : ℤ → Γ) (x : Γ) (j : ℕ) (i : ℤ) : Mark :=
  if (j:ℤ) ≤ i ∧ i < width Γ then marker b x (within b i) else profile b f i

@[simp] theorem patch_start (b : Γ) (f : ℤ → Γ) (x : Γ) : patch b f x (width Γ) = profile b f := by
  funext i
  have h : ¬ ((width Γ:ℤ) ≤ i ∧ i < width Γ) := by omega
  simp [patch,h]

theorem patch_write (b : Γ) (f : ℤ → Γ) (x : Γ) (j : Fin (width Γ)) :
    assign (patch b f x (j.val+1)) (j.val:ℤ) (marker b x j) = patch b f x j.val := by
  funext i
  by_cases hi : i = j.val
  · subst i
    have h : (j.val:ℤ) < width Γ := Int.ofNat_lt.mpr j.isLt
    simp [assign,patch,h]
  · have he : (j.val:ℤ)+1 ≤ i ↔ (j.val:ℤ) ≤ i := by omega
    simp [assign,patch,hi,he]

theorem patch_finish (b : Γ) (f : ℤ → Γ) (x : Γ) :
    patch b f x 0 = profile b (assign f 0 x) := by
  funext i
  unfold patch profile
  have hw : 0 < (width Γ : ℤ) := Int.ofNat_lt.mpr (width_pos b)
  have he : i/(width Γ:ℤ) = 0 ↔ 0 ≤ i ∧ i < width Γ := by
    constructor
    · intro h
      have hm := Int.emod_nonneg i (ne_of_gt hw)
      have hl := Int.emod_lt_of_pos i hw
      have H := Int.emod_add_ediv i (width Γ:ℤ)
      rw [h,Int.mul_zero,Int.add_zero] at H
      omega
    · rintro ⟨h₁,h₂⟩
      exact Int.ediv_eq_zero_of_lt h₁ h₂
  by_cases hh : 0 ≤ i ∧ i < width Γ <;> simp [assign,he,hh]

end Grid.GreedyRun.BlockCode
