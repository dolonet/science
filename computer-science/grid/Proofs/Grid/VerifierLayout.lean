import Grid.VerifierMeter

/-! Generating cell coordinates and truth-table addresses from the dimensions.
The first axis is the least significant digit of the mixed-radix index. -/
namespace Grid.Verifier.Loop
open Finset
variable {d n : ℕ} {h : Fin d → ℤ}

def coords : {d : ℕ} → (Fin d → ℤ) → ℕ → Fin d → ℤ
  | 0, _, _, i => Fin.elim0 i
  | _+1, h, x, i => Fin.cases ((x % (h 0).toNat : ℕ) + (1 : ℤ))
      (coords (h ∘ Fin.succ) (x/(h 0).toNat)) i

theorem volume_step (h : Fin (d+1) → ℤ) :
    volume h = (h 0).toNat * volume (h ∘ Fin.succ) := by
  simp [volume,Fin.prod_univ_succ]

theorem coords_mem (hh : ∀ i, 1 ≤ h i) (x : ℕ) : coords h x ∈ screen h := by
  rw [mem_screen]
  induction d generalizing x with
  | zero => intro i; exact Fin.elim0 i
  | succ d ih =>
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [coords,Fin.cases_zero]
      have hp := hh 0
      have ht := Int.toNat_of_nonneg (show 0 ≤ h 0 from le_trans (by decide : (0:ℤ) ≤ 1) hp)
      have := Nat.mod_lt x (show 0 < (h 0).toNat from Int.toNat_le_toNat hp)
      omega
    · simp only [coords,Fin.cases_succ,Function.comp_apply]
      exact ih (h:=h ∘ Fin.succ) (fun u => hh _) _ j

theorem coords_inj (hh : ∀ i, 1 ≤ h i) (x y : ℕ) (hx : x < volume h)
    (hy : y < volume h) (he : coords h x = coords h y) : x = y := by
  induction d generalizing x y with
  | zero =>
    simp [volume] at hx hy
    omega
  | succ d ih =>
    have hp : 0 < (h 0).toNat := Int.toNat_le_toNat (hh 0)
    have hm := congrFun he 0
    simp only [coords,Fin.cases_zero,add_left_inj,Int.ofNat_inj] at hm
    have ht : coords (h ∘ Fin.succ) (x/(h 0).toNat) =
        coords (h ∘ Fin.succ) (y/(h 0).toNat) := by
      funext i
      simpa only [coords,Fin.cases_succ] using congrFun he (Fin.succ i)
    rw [volume_step,mul_comm] at hx hy
    have eq := ih (h:=h ∘ Fin.succ) (fun u => hh _) _ _
      ((Nat.div_lt_iff_lt_mul hp).mpr hx) ((Nat.div_lt_iff_lt_mul hp).mpr hy) ht
    calc
      x = _ := (Nat.div_add_mod x (h 0).toNat).symm
      _ = y := by rw [eq,hm,Nat.div_add_mod]

noncomputable def cellMap (hh : ∀ i, 1 ≤ h i) : Fin (volume h) ≃ ↥(screen h) :=
  Equiv.ofBijective (fun i => ⟨coords h i.val,coords_mem hh i.val⟩) (by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨?_,by simp [screen_card]⟩
    intro x y he
    exact Fin.ext (coords_inj hh _ _ x.isLt y.isLt (congrArg Subtype.val he)))

theorem bits_inj (x y : ℕ) (hx : x < 2^n) (hy : y < 2^n)
    (he : ∀ i : Fin n, x.testBit i.val = y.testBit i.val) : x = y := by
  induction n generalizing x y with
  | zero => simp at hx hy; omega
  | succ n ih =>
    have h0 := he 0
    simp only [Fin.val_zero,Nat.testBit_zero,decide_eq_decide] at h0
    rw [pow_succ] at hx hy
    have hq : x/2 = y/2 := by
      apply ih _ _ (by omega) (by omega)
      intro i
      simpa only [Fin.val_succ,Nat.testBit_succ] using he i.succ
    omega

variable {X : Window d}

def rowSupport (c : Fin n ≃ ↥X) (e : Fin (2^n)) : Address X :=
  ⟨(univ.filter (fun i : Fin n => e.val.testBit i.val = true)).image (fun i => (c i).val),by
    apply mem_powerset.mpr
    intro u hu
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    exact (c i).property⟩

theorem row_mem (c : Fin n ≃ ↥X) (e : Fin (2^n)) (i : Fin n) :
    (c i).val ∈ (rowSupport c e).val ↔ e.val.testBit i.val = true := by
  constructor
  · intro hm
    obtain ⟨j,hj,h⟩ := mem_image.mp hm
    rw [← c.injective (Subtype.ext h)]
    exact (mem_filter.mp hj).2
  · exact fun h => mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩

noncomputable def rowMap (c : Fin n ≃ ↥X) : Fin (2^n) ≃ Address X :=
  Equiv.ofBijective (rowSupport c) (by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    have hn : n = X.card := by simpa using Fintype.card_congr c
    refine ⟨?_,by simp [Address,hn]⟩
    intro x y he
    apply Fin.ext (bits_inj _ _ x.isLt y.isLt ?_)
    intro i
    apply Bool.eq_iff_iff.mpr
    rw [← row_mem c,← row_mem c,he])

noncomputable def layout (hh : ∀ i, 1 ≤ h i) :
    Layout (screen h) (volume h) (2^volume h) := ⟨cellMap hh,rowMap (cellMap hh)⟩

end Grid.Verifier.Loop
