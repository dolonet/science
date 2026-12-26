import Grid.IsolationCountsScreen
import Grid.IsolationPatterns
import Grid.IsolationRow
import Grid.EstimatesSampleCounts

/-!
# Sections 4 and 5. Reproducible small exact counts

Fix the order of two differences so that their values reduce entirely by
arithmetic. All computations here use the kernel's ordinary reduction.
-/

namespace Grid.Differences
open Finset
variable {ι : Type} [DecidableEq ι] {R : Type} [CommRing R]

theorem prev_comm (i j : ι) (x : ι → ℕ) :
    prev i (prev j x) = prev j (prev i x) := by
  funext k
  by_cases a : k = i <;> by_cases b : k = j <;> simp [prev,a,b] <;> split <;> rfl

theorem diff_comm (i j : ι) (f : (ι → ℕ) → R) :
    diff i (diff j f) = diff j (diff i f) := by
  funext x
  unfold diff
  rw [prev_comm i j x]
  ring

theorem passes_perm {s t : List ι} (hp : List.Perm s t) (f : (ι → ℕ) → R) :
    passes s f = passes t f := by
  induction hp generalizing f with
  | nil => rfl
  | cons i _ ih => rw [passes,passes,ih]
  | swap i j l =>
    rw [passes,passes,passes,passes]
    rw [diff_comm i j (diff j f),diff_comm i j f,
      diff_comm i j (diff j (diff i f)),diff_comm i j (diff i f)]
  | trans _ _ ih ih' => exact (ih f).trans (ih' f)

theorem bool_order (f : (Bool → ℕ) → R) :
    passes univ.toList f = passes [true,false] f := by
  apply passes_perm
  rw [List.perm_ext_iff_of_nodup (nodup_toList _) (by decide)]
  intro b
  cases b <;> simp

end Grid.Differences

namespace Grid.SmallNumbers
open Finset Differences Classes

def dims (a b : ℤ) := fun x : Bool => if x then a else b

def twoThree := dims 2 3

theorem pos (i : Bool) : 1 ≤ twoThree i := by cases i <;> decide

theorem six : volume twoThree = 6 := by rw [volume,Fintype.prod_bool]; decide

def hc (c : ℕ) (h : Bool → ℤ) :=
  (passes [true,false] (fun x => (c:ℤ)^(x true*x false) - 1) (lengths h)).toNat

def gc (h : Bool → ℤ) :=
  (passes [true,false] (fun x => (3:ℤ)^(x true*x false) * 2^(6-x true*x false) - 2^6)
    (lengths h)).toNat / 2^(6 - (h true).toNat * (h false).toNat)

theorem hc_eq (c : ℕ) (h1 : 1 ≤ c) {h : Bool → ℤ} (hh : h ∈ screen twoThree) :
    Grid.H c h = hc c h := by
  have key := congrArg Int.toNat (same_H c h1 hh)
  rw [Int.toNat_natCast,← proposition11 _ _ (pos_lengths hh),bool_order] at key
  simp only [Fintype.prod_bool] at key
  exact key.symm

theorem gc_eq {h : Bool → ℤ} (hh : h ∈ screen twoThree) :
    spanningBlack h = gc h := by
  have he : ∏ i, lengths h i ≤ 6 := by
    rw [← six]; exact prod_le_prod' fun i _ => le_lengths hh i
  have e := integer_black 6 _ (pos_lengths hh) he
  rw [bool_order,same_G hh] at e
  have key := congrArg Int.toNat e
  rw [show (2:ℤ) = ((2:ℕ):ℤ) from rfl,← Int.natCast_pow,
    ← Int.natCast_mul,Int.toNat_natCast] at key
  have same : (inputG 6 : (Bool → ℕ) → ℤ) =
      fun x => 3^(x true*x false) * 2^(6-x true*x false) - 2^6 := by
    funext x
    simp only [inputG,Fintype.prod_bool]
  rw [same,Fintype.prod_bool] at key
  rw [gc,key]
  exact (Nat.mul_div_cancel_left _ (by positivity)).symm

theorem six_shapes (f : (Bool → ℤ) → ℕ) :
    ∑ h ∈ screen twoThree, f h =
      f (dims 1 1) + f (dims 1 2) + f (dims 1 3) +
      f (dims 2 1) + f (dims 2 2) + f (dims 2 3) := by
  let L : Finset (Bool → ℤ) :=
    {dims 1 1,dims 1 2,dims 1 3,dims 2 1,dims 2 2,dims 2 3}
  have eq : screen twoThree = L := by
    apply Eq.symm
    apply eq_of_subset_of_card_le
    · intro h hm
      simp only [L,mem_insert,mem_singleton] at hm
      rcases hm with rfl|rfl|rfl|rfl|rfl|rfl <;> apply mem_screen.mpr <;>
        intro k <;> cases k <;> decide
    · rw [screen_card,six]
      decide
  rw [eq]
  dsimp only [L]
  repeat rw [sum_insert (by decide)]
  rw [sum_singleton]
  omega


theorem figures_23 : (figures (axes Bool) (screen twoThree)).card = 44 := by
  rw [theorem10_figures]
  refine Eq.trans (sum_congr rfl fun _ hh => hc_eq 2 (by decide) hh) ?_
  rw [six_shapes]
  decide

theorem patches_23 : (patches twoThree).card = 98 := by
  rw [theorem10_patches,six_shapes]
  simp only [volume,Fintype.prod_bool]
  decide

theorem full_23 : (fullSearches (screen twoThree)).card = 630 := by
  rw [theorem10_full]
  refine Eq.trans (sum_congr rfl fun _ hh => hc_eq 3 (by decide) hh) ?_
  rw [six_shapes]
  decide

theorem searches_23 : (searches (screen twoThree)).card = 970 := by
  rw [theorem10_searches]
  refine Eq.trans (sum_congr rfl fun h hh => congrArg
    (fun z => z * (2^places twoThree h - 1)) (hc_eq 3 (by decide) hh)) ?_
  rw [six_shapes]
  simp only [places,volume,Fintype.prod_bool]
  decide

theorem representable_23 : (good (screen twoThree)).card = 200 := by
  rw [theorem10_good]
  refine Eq.trans (sum_congr rfl fun _ hh => gc_eq hh) ?_
  rw [six_shapes]
  decide

theorem spanning_23 : spanningBlack twoThree = 177 := by
  rw [gc_eq (full_sides (n:=twoThree) pos)]
  decide

theorem both_23 : (figures (axes Bool) (screen twoThree) ∩ searches (screen twoThree)).card = 32 := by
  rw [card_figure_searches (n:=twoThree) pos,hc_eq 2 (by decide) (full_sides (n:=twoThree) pos)]
  decide

theorem samples_23 :
    (sample (screen twoThree) ∩ good (screen twoThree)).card = 23 ∧
    (sample (screen twoThree)).card = 792 := by
  have a := Estimates.sample_numerator (n:=twoThree) pos
  have b := Estimates.sample_denominator (n:=twoThree) pos (by rw [six]; decide)
  rw [spanning_23,representable_23] at a
  rw [spanning_23,searches_23] at b
  omega


def tableCounts {α : Type} [DecidableEq α] (F : Family α) :=
  ((F.having (true,true,true,true,true)).card,
   (F.having (true,true,false,false,false)).card,
   (F.having (false,true,true,true,true)).card,
   (F.having (false,true,false,true,true)).card,
   (F.having (false,true,false,false,false)).card,
   (F.having (false,false,true,true,true)).card,
   (F.having (false,false,false,true,true)).card,
   (F.having (false,false,false,false,true)).card,
   (F.having (false,false,false,false,false)).card)

theorem tableCounts_eq {α : Type} [DecidableEq α] (F : Family α) :
    tableCounts F =
      (F.b,F.V.card-F.b,F.V.card-F.b,F.g-F.V.card,
      F.M.card+F.b-(F.V.card+F.g),F.I.card-F.V.card,F.S.card+F.V.card-(F.g+F.I.card),
      F.R.card-F.S.card,F.U.card+F.g-(F.M.card+F.R.card)) := by
  obtain ⟨a,b,c,d,e,f,g,h,i⟩ := F.rowCounts
  rw [tableCounts,a,b,c,d,e,f,g,h,i]

theorem counts_rectangle {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℤ}
    (hn : ∀ i, 1 ≤ n i) :
    let v := (figures (axes ι) (screen n)).card
    let i := (patches n).card
    let s := (fullSearches (screen n)).card
    let r := (searches (screen n)).card
    let g := (good (screen n)).card
    let b := (figures (axes ι) (screen n) ∩ searches (screen n)).card
    tableCounts (rectangle hn) =
      (b,v-b,v-b,g-v,2^v+b-(v+g),i-v,s+v-(g+i),r-s,2^(2^volume n)+g-(2^v+r)) := by
  dsimp only
  rw [tableCounts_eq]
  dsimp only [Family.b,Family.g,rectangle]
  rw [good_eq,card_dictionaries,card_universe,screen_card]

theorem twoByThreeCounts :
    tableCounts (rectangle (n:=twoThree) pos) =
      (32,12,12,156,2^44-212,54,376,340,2^64-2^44-770) := by
  rw [counts_rectangle,figures_23,patches_23,full_23,searches_23,
    representable_23,both_23,six]
  rfl

theorem threeCellCounts {ι : Type} [Fintype ι] [DecidableEq ι] (i : ι) :
    tableCounts (rectangle (n:=Longitudinal.rod i 2) (Row.pos i 2)) =
      (2,2,2,1,9,10,3,20,207) := by
  rw [counts_rectangle,Row.figures_count,Row.patches_count,Row.full_count,Row.search_count,
    Row.good_count,Row.figure_search_count,Longitudinal.rod_volume]
  rfl

end Grid.SmallNumbers

