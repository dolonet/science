import Grid.IsolationNumbers
import Grid.EstimatesMultiple

/-! Table 2. Integers and exact rounding intervals, without floating point. -/
namespace Grid.Percentages
open Finset Differences SmallNumbers Estimates
def sq (s : ℕ) := dims s s
def cell (a b : ℕ) := dims (a+1) (b+1)

theorem volume_sq (s : ℕ) : volume (sq s) = s*s := by
  simp [volume,sq,dims,Fintype.prod_bool,pow_two]

theorem sq_pos {s : ℕ} (hs : 2 ≤ s) (i : Bool) : 1 ≤ sq s i := by
  cases i <;> simp only [sq,dims,if_false,if_true,Bool.false_eq_true] <;> omega

theorem hc_square (s : ℕ) {h : Bool → ℤ} (hh : h ∈ screen (sq s)) :
    Grid.H 3 h = hc 3 h := by
  have key := congrArg Int.toNat (same_H 3 (by decide) hh)
  rw [Int.toNat_natCast,← proposition11 _ _ (pos_lengths hh),bool_order] at key
  simp only [Fintype.prod_bool] at key
  exact key.symm

def black (s : ℕ) (h : Bool → ℤ) :=
  (passes [true,false] (fun x => (3:ℤ)^(x true*x false) * 2^(s*s-x true*x false) - 2^(s*s))
    (lengths h)).toNat / 2^(s*s - (h true).toNat * (h false).toNat)

theorem black_square (s : ℕ) {h : Bool → ℤ} (hh : h ∈ screen (sq s)) :
    spanningBlack h = black s h := by
  have he : ∏ i, lengths h i ≤ s*s := by
    rw [← volume_sq]; exact prod_le_prod' fun i _ => le_lengths hh i
  have e := integer_black (s*s) _ (pos_lengths hh) he
  rw [bool_order,same_G hh] at e
  have key := congrArg Int.toNat e
  rw [show (2:ℤ) = ((2:ℕ):ℤ) from rfl,← Int.natCast_pow,
    ← Int.natCast_mul,Int.toNat_natCast] at key
  have same : (inputG (s*s) : (Bool → ℕ) → ℤ) =
      fun x => 3^(x true*x false) * 2^(s*s-x true*x false) - 2^(s*s) := by
    funext x
    simp only [inputG,Fintype.prod_bool]
  rw [same,Fintype.prod_bool] at key
  rw [black,key]
  exact (Nat.mul_div_cancel_left _ (by positivity)).symm

def addUp (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => addUp f k + f k

theorem addUp_sum (f : ℕ → ℕ) (s : ℕ) : addUp f s = ∑ i ∈ range s, f i := by
  induction s with
  | zero => simp [addUp]
  | succ k h => rw [addUp,h,sum_range_succ]

def total (s : ℕ) (f : (Bool → ℤ) → ℕ) :=
  addUp (fun a => addUp (fun b => f (cell a b)) s) s

theorem total_sum (s : ℕ) (f : (Bool → ℤ) → ℕ) :
    total s f = ∑ h ∈ screen (sq s), f h := by
  let g := fun p : ℕ × ℕ => cell p.1 p.2
  have hx : (range s ×ˢ range s).image g = screen (sq s) := by
    apply eq_of_subset_of_card_le
    · intro h hh
      obtain ⟨⟨a,b⟩,hp,rfl⟩ := mem_image.mp hh
      simp only [mem_product,mem_range] at hp
      apply mem_screen.mpr
      intro i
      cases i <;> simp [g,cell,dims,sq] <;> omega
    · have inj : Function.Injective g := by
        rintro ⟨a,b⟩ ⟨c,d⟩ e
        have h₁ := congrFun e true
        have h₂ := congrFun e false
        simp [g,cell,dims] at h₁ h₂
        exact Prod.ext h₁ h₂
      rw [screen_card,volume_sq,card_image_of_injective _ inj,card_product,card_range]
  rw [← hx,sum_image,Finset.sum_product]
  · simp only [total,addUp_sum,g]
  · rintro ⟨a,b⟩ _ ⟨c,d⟩ _ e
    have h₁ := congrFun e true
    have h₂ := congrFun e false
    simp [g,cell,dims] at h₁ h₂
    exact Prod.ext h₁ h₂

def starts (s : ℕ) (h : Bool → ℤ) :=
  ((s:ℤ)-h true+1).toNat * ((s:ℤ)-h false+1).toNat

def allCount (s : ℕ) := total s fun h => hc 3 h * (2^starts s h - 1)
def goodCount (s : ℕ) := total s (black s)

theorem square_counts (s : ℕ) :
    (searches (screen (sq s))).card = allCount s ∧
    (good (screen (sq s))).card = goodCount s := by
  rw [theorem10_searches,theorem10_good,allCount,goodCount,total_sum,total_sum]
  refine ⟨sum_congr rfl fun h hh => ?_,sum_congr rfl fun _ hh => black_square s hh⟩
  rw [hc_square s hh]
  simp [places,volume,Fintype.prod_bool,sq,dims,starts]

def Rounded (num den value scale : ℕ) : Prop :=
  (2*value-1)*den < 200*scale*num ∧ 200*scale*num < (2*value+1)*den

def Report (s a b p k : ℕ) :=
  Rounded (goodCount s) (allCount s) a 100 ∧
  Rounded (goodCount s - black s (sq s)) (allCount s - black s (sq s) - 1) b k ∧
  Rounded (goodCount s - black s (sq s)) (allCount s + 1 - 3^(s*s)) p 100

set_option maxRecDepth 8192 in
theorem squareSide3 : Report 3 2927 2287 1160 1000 := by
  unfold Report Rounded
  decide


set_option maxRecDepth 8192 in
theorem squareSide4 : Report 4 4546 1667 2828 1000 := by
  unfold Report Rounded
  decide

set_option maxRecDepth 8192 in
theorem squareSide8 : Report 8 8556 1733 8213 10000 := by
  unfold Report Rounded
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem squareSide16 : Report 16 9939 7595 9924 10000000 := by
  unfold Report Rounded
  decide

theorem actual {s a b p k : ℕ} (hs : 2 ≤ s) (h : Report s a b p k) :
    let X := screen (sq s)
    Rounded (good X).card (searches X).card a 100 ∧
    Rounded (sample X ∩ good X).card (sample X).card b k ∧
    Rounded (multipleSample X ∩ good X).card (multipleSample X).card p 100 := by
  have hn := sq_pos hs
  have hx : 1 < volume (sq s) := by rw [volume_sq]; nlinarith
  have hu : 1 < (screen (sq s)).card := by rwa [screen_card]
  have e := sample_numerator (n:=sq s) hn
  have f := sample_denominator (n:=sq s) hn hx
  have g := multiple_card (axes Bool) (card_pos.mp (by omega : 0 < (screen (sq s)).card))
  have fe := black_square s (h:=sq s) (mem_screen.mpr fun i => ⟨hn i,le_rfl⟩)
  rw [screen_card,volume_sq,(square_counts s).1] at g
  rw [fe,(square_counts s).2] at e
  rw [fe,(square_counts s).1] at f
  dsimp only
  rw [shared_numerator (axes Bool) hu,(square_counts s).1,(square_counts s).2,
    show (sample (screen (sq s)) ∩ good (screen (sq s))).card =
      goodCount s - black s (sq s) from Nat.eq_sub_of_add_eq e,
    show (sample (screen (sq s))).card = allCount s - black s (sq s) - 1 by
      rw [← f,show ∀ x y : ℕ, x+y+1-y-1=x by intros; omega],
    show (multipleSample (screen (sq s))).card = allCount s + 1 - 3^(s*s) by omega]
  exact h

end Grid.Percentages
