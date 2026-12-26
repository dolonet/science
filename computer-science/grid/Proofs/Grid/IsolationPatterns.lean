import Grid.IsolationIntersections
import Mathlib.Tactic.Tauto

/-!
# Supplement to Section 5. Joint membership table

Rows are labeled by the five bits in the paper, in order V, MV, I, S, R.
The subtraction in each reported count is a subtraction of naturals
after all positive terms have been added.
-/

namespace Grid.Classes
open Finset
variable {α : Type} [DecidableEq α]

structure Family (α : Type) [DecidableEq α] where
  V : Finset α
  M : Finset α
  I : Finset α
  S : Finset α
  R : Finset α
  U : Finset α
  vm : V ⊆ M
  mu : M ⊆ U
  isub : I ⊆ S
  sr : S ⊆ R
  ru : R ⊆ U
  vr : V ∩ R = V ∩ I
  mr : M ∩ R = M ∩ S
  mi : (M ∩ I).card = V.card

namespace Family
variable (F : Family α)

abbrev Flags := Bool × Bool × Bool × Bool × Bool

def flags (x : α) : Flags :=
  (decide (x ∈ F.V),decide (x ∈ F.M),decide (x ∈ F.I),decide (x ∈ F.S),decide (x ∈ F.R))

def having (b : Flags) := F.U.filter (fun x => F.flags x = b)

def b := (F.V ∩ F.R).card
def g := (F.M ∩ F.R).card

theorem constraints {x : α} (hu : x ∈ F.U) :
    (x ∈ F.V → x ∈ F.M) ∧ (x ∈ F.I → x ∈ F.S) ∧ (x ∈ F.S → x ∈ F.R) ∧
    (x ∈ F.V → x ∈ F.R → x ∈ F.I) ∧ (x ∈ F.M → x ∈ F.R → x ∈ F.S) ∧ x ∈ F.U :=
  ⟨fun h => F.vm h,fun h => F.isub h,fun h => F.sr h,
    fun v r => (mem_inter.mp (F.vr ▸ (mem_inter.mpr ⟨v,r⟩ : x ∈ F.V ∩ F.R))).2,
    fun m r => (mem_inter.mp (F.mr ▸ (mem_inter.mpr ⟨m,r⟩ : x ∈ F.M ∩ F.R))).2,hu⟩


theorem exhaustive {x : α} (hu : x ∈ F.U) :
    F.flags x = (true,true,true,true,true) ∨
    F.flags x = (true,true,false,false,false) ∨
    F.flags x = (false,true,true,true,true) ∨
    F.flags x = (false,true,false,true,true) ∨
    F.flags x = (false,true,false,false,false) ∨
    F.flags x = (false,false,true,true,true) ∨
    F.flags x = (false,false,false,true,true) ∨
    F.flags x = (false,false,false,false,true) ∨
    F.flags x = (false,false,false,false,false) := by
  obtain ⟨vm,isub,sr,vr,mr,_⟩ := F.constraints hu
  simp only [flags,Prod.mk.injEq,decide_eq_true_eq,decide_eq_false_iff_not]
  by_cases hv : x ∈ F.V
  · have m := vm hv
    by_cases hr : x ∈ F.R
    · have ii := vr hv hr
      exact Or.inl ⟨hv,m,ii,isub ii,hr⟩
    exact Or.inr (Or.inl ⟨hv,m,fun hi => hr (sr (isub hi)),fun hs => hr (sr hs),hr⟩)
  right; right
  by_cases hm : x ∈ F.M
  · by_cases hi : x ∈ F.I
    · exact Or.inl ⟨hv,hm,hi,isub hi,sr (isub hi)⟩
    by_cases hr : x ∈ F.R
    · exact Or.inr (Or.inl ⟨hv,hm,hi,mr hm hr,hr⟩)
    exact Or.inr (Or.inr (Or.inl ⟨hv,hm,hi,fun hs => hr (sr hs),hr⟩))
  right; right; right
  by_cases hi : x ∈ F.I
  · exact Or.inl ⟨hv,hm,hi,isub hi,sr (isub hi)⟩
  right
  by_cases hs : x ∈ F.S
  · exact Or.inl ⟨hv,hm,hi,hs,sr hs⟩
  right
  by_cases hr : x ∈ F.R
  · exact Or.inl ⟨hv,hm,hi,hs,hr⟩
  exact Or.inr ⟨hv,hm,hi,hs,hr⟩

theorem row11111 :
    F.having (true,true,true,true,true) = F.V ∩ F.R := by
  ext x
  simp only [having,mem_filter,flags,Prod.mk.injEq,decide_eq_true_eq,
    decide_eq_false_iff_not,mem_sdiff,mem_inter,mem_union]
  constructor
  · exact fun ⟨_,v,_,_,_,r⟩ => ⟨v,r⟩
  · rintro ⟨v,r⟩
    have hu := F.ru r
    have i := (F.constraints hu).2.2.2.1 v r
    exact ⟨hu,v,F.vm v,i,F.isub i,r⟩

theorem row11000 :
    F.having (true,true,false,false,false) = F.V \ F.R := by
  ext x
  simp only [having,mem_filter,flags,Prod.mk.injEq,decide_eq_true_eq,
    decide_eq_false_iff_not,mem_sdiff,mem_inter,mem_union]
  constructor
  · exact fun ⟨_,v,_,_,_,r⟩ => ⟨v,r⟩
  · rintro ⟨v,r⟩
    exact ⟨F.mu (F.vm v),v,F.vm v,fun i => r (F.sr (F.isub i)),fun s => r (F.sr s),r⟩

theorem row01111 :
    F.having (false,true,true,true,true) = (F.M ∩ F.I) \ F.V := by
  ext x
  simp only [having,mem_filter,flags,Prod.mk.injEq,decide_eq_true_eq,
    decide_eq_false_iff_not,mem_sdiff,mem_inter,mem_union]
  constructor
  · exact fun ⟨_,v,m,i,_,_⟩ => ⟨⟨m,i⟩,v⟩
  · rintro ⟨⟨m,i⟩,v⟩
    exact ⟨F.mu m,v,m,i,F.isub i,F.sr (F.isub i)⟩

theorem row01011 :
    F.having (false,true,false,true,true) = (F.M ∩ F.R) \ F.I := by
  ext x
  simp only [having,mem_filter,flags,Prod.mk.injEq,decide_eq_true_eq,
    decide_eq_false_iff_not,mem_sdiff,mem_inter,mem_union]
  constructor
  · exact fun ⟨_,_,m,i,_,r⟩ => ⟨⟨m,r⟩,i⟩
  · rintro ⟨⟨m,r⟩,i⟩
    have h := F.constraints (F.mu m)
    exact ⟨F.mu m,fun v => i (h.2.2.2.1 v r),m,i,h.2.2.2.2.1 m r,r⟩

theorem row01000 :
    F.having (false,true,false,false,false) = F.M \ (F.V ∪ (F.M ∩ F.R)) := by
  ext x
  simp only [having,mem_filter,flags,Prod.mk.injEq,decide_eq_true_eq,
    decide_eq_false_iff_not,mem_sdiff,mem_inter,mem_union]
  constructor
  · exact fun ⟨_,v,m,_,_,r⟩ => ⟨m,fun h => h.elim v (fun k => r k.2)⟩
  · rintro ⟨m,e⟩
    have r : x ∉ F.R := fun h => e (Or.inr ⟨m,h⟩)
    exact ⟨F.mu m,fun v => e (Or.inl v),m,fun i => r (F.sr (F.isub i)),fun s => r (F.sr s),r⟩

theorem row00111 :
    F.having (false,false,true,true,true) = F.I \ F.M := by
  ext x
  simp only [having,mem_filter,flags,Prod.mk.injEq,decide_eq_true_eq,
    decide_eq_false_iff_not,mem_sdiff,mem_inter,mem_union]
  constructor
  · exact fun ⟨_,_,m,i,_,_⟩ => ⟨i,m⟩
  · rintro ⟨i,m⟩
    exact ⟨F.ru (F.sr (F.isub i)),fun v => m (F.vm v),m,i,F.isub i,F.sr (F.isub i)⟩

theorem row00011 :
    F.having (false,false,false,true,true) = F.S \ (F.I ∪ (F.M ∩ F.S)) := by
  ext x
  simp only [having,mem_filter,flags,Prod.mk.injEq,decide_eq_true_eq,
    decide_eq_false_iff_not,mem_sdiff,mem_inter,mem_union]
  constructor
  · exact fun ⟨_,_,m,i,s,_⟩ => ⟨s,fun h => h.elim i (fun k => m k.1)⟩
  · rintro ⟨s,e⟩
    have m : x ∉ F.M := fun h => e (Or.inr ⟨h,s⟩)
    exact ⟨F.ru (F.sr s),fun v => m (F.vm v),m,fun i => e (Or.inl i),s,F.sr s⟩

theorem row00001 :
    F.having (false,false,false,false,true) = F.R \ F.S := by
  ext x
  simp only [having,mem_filter,flags,Prod.mk.injEq,decide_eq_true_eq,
    decide_eq_false_iff_not,mem_sdiff,mem_inter,mem_union]
  constructor
  · exact fun ⟨_,_,_,_,s,r⟩ => ⟨r,s⟩
  · rintro ⟨r,s⟩
    have m : x ∉ F.M := fun h => s ((F.constraints (F.ru r)).2.2.2.2.1 h r)
    exact ⟨F.ru r,fun v => m (F.vm v),m,fun i => s (F.isub i),s,r⟩

theorem row00000 :
    F.having (false,false,false,false,false) = F.U \ (F.M ∪ F.R) := by
  ext x
  simp only [having,mem_filter,flags,Prod.mk.injEq,decide_eq_true_eq,
    decide_eq_false_iff_not,mem_sdiff,mem_inter,mem_union]
  constructor
  · exact fun ⟨u,_,m,_,_,r⟩ => ⟨u,fun h => h.elim m r⟩
  · rintro ⟨u,e⟩
    have r : x ∉ F.R := fun h => e (Or.inr h)
    exact ⟨u,fun v => e (Or.inl (F.vm v)),fun m => e (Or.inl m),
      fun i => r (F.sr (F.isub i)),fun s => r (F.sr s),r⟩

theorem rowCounts :
    (F.having (true,true,true,true,true)).card = F.b ∧
    (F.having (true,true,false,false,false)).card = F.V.card - F.b ∧
    (F.having (false,true,true,true,true)).card = F.V.card - F.b ∧
    (F.having (false,true,false,true,true)).card = F.g - F.V.card ∧
    (F.having (false,true,false,false,false)).card = F.M.card + F.b - (F.V.card + F.g) ∧
    (F.having (false,false,true,true,true)).card = F.I.card - F.V.card ∧
    (F.having (false,false,false,true,true)).card = F.S.card + F.V.card - (F.g + F.I.card) ∧
    (F.having (false,false,false,false,true)).card = F.R.card - F.S.card ∧
    (F.having (false,false,false,false,false)).card = F.U.card + F.g - (F.M.card + F.R.card) := by
  have vir : F.M ∩ F.I ∩ F.V = F.V ∩ F.R := by
    rw [F.vr]
    ext x
    have vm : x ∈ F.V → x ∈ F.M := fun h => F.vm h
    simp only [mem_inter]
    tauto
  have mri : F.M ∩ F.R ∩ F.I = F.M ∩ F.I := by
    ext x
    have ir : x ∈ F.I → x ∈ F.R := fun h => F.sr (F.isub h)
    simp only [mem_inter]
    tauto
  have vmr : F.V ∩ (F.M ∩ F.R) = F.V ∩ F.R := by
    ext x
    have vm : x ∈ F.V → x ∈ F.M := fun h => F.vm h
    simp only [mem_inter]
    tauto
  have ims : F.I ∩ (F.M ∩ F.S) = F.M ∩ F.I := by
    ext x
    have isub : x ∈ F.I → x ∈ F.S := fun h => F.isub h
    simp only [mem_inter]
    tauto
  rw [row11111,row11000,row01111,row01011,row01000,row00111,row00011,row00001,row00000]
  have h1 := card_sdiff_add_card_inter F.V F.R
  have h2 := card_sdiff_add_card_inter (F.M ∩ F.I) F.V
  rw [vir,F.mi] at h2
  have h3 := card_sdiff_add_card_inter (F.M ∩ F.R) F.I
  rw [mri,F.mi] at h3
  have h4 := card_union_add_card_inter F.V (F.M ∩ F.R)
  rw [vmr] at h4
  have h5 := card_sdiff_add_card_inter F.I F.M
  rw [inter_comm,F.mi] at h5
  have h6 := card_union_add_card_inter F.I (F.M ∩ F.S)
  rw [ims,F.mi] at h6
  have hg := congrArg Finset.card F.mr
  have h7 := card_union_add_card_inter F.M F.R
  rw [card_sdiff (union_subset F.vm (inter_subset_left F.M F.R)),
    card_sdiff (union_subset F.isub (inter_subset_right F.M F.S)),
    card_sdiff F.sr,card_sdiff (union_subset F.mu F.ru)]
  unfold b g
  omega

end Family

variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℤ}

noncomputable def rectangle (hn : ∀ i, 1 ≤ n i) : Family (Finset (Finset (ι → ℤ))) where
  V := figures (axes ι) (screen n)
  M := dictionaries (axes ι) (screen n)
  I := patches n
  S := fullSearches (screen n)
  R := searches (screen n)
  U := universeOf (screen n)
  vm := figures_sub _ _
  mu := dictionaries_sub _ _
  isub := patches_sub _
  sr := full_sub _
  ru := searches_sub _
  vr := (figure_intersections hn).1
  mr := (good_eq _ _).trans (full_good _ _).symm
  mi := card_representable_patches _

end Grid.Classes

