import Grid.PlainRunCapture
import Grid.LBankCompiler
import Grid.LBankBoot
import Grid.RSpaceWidth
import Grid.RegisterDecision

/-! Build a fixed-width bank from the raw input and run a fixed scalar
program. The final Bool test writes precisely one output event. -/
namespace Grid.PlainRun

open Closed Closed.Code Closed.Register
open LBank
open Grid.Register (Expr initial)
open Grid.Register.RSpace (allowance need allowance_poly pow_wordWidth)

abbrev EnvSize := 2

def startEnv : Env EnvSize := ⟨0,1,fun _ => 1,by decide,by decide,by intro _; change 1 < 2; decide⟩

theorem holds_start {r : ℕ} (hr : 2 ≤ r) (x : List Bool) :
    Holds (r:=r) startEnv (initial x) (atStart r x.length) := by
  have h : (reg (r:=r) 1) ≠ reg 0 := reg_ne (by omega) (by omega) (by decide)
  refine ⟨?_,?_,?_⟩
  · change Function.update (fun _ => 0) (reg 0) x.length (reg (r:=r) 0) = x.length
    exact Function.update_same ..
  · change Function.update (fun _ => 0) (reg 0) x.length (reg (r:=r) 1) = CircuitTape.littleValue []
    rw [Function.update_noteq h]
    rfl
  · intro _
    change Function.update (fun _ => 0) (reg 0) x.length (reg (r:=r) 1) = 0
    rw [Function.update_noteq h]

def answer (i : Fin r) : Code r := ifOne i (.atom (.emit true)) (.atom (.emit false))

theorem answer_eval (x : Tape) (w : ℕ) (v : Values r) (hv : Fits v w) (i : Fin r) :
    ∃ t, Changes (answer i) x w v [decide (v i = 1)] t := by
  unfold answer ifOne
  by_cases h : v i = 0
  · refine ⟨v,ifZero_changes x w v hv i _ _ ?_⟩
    simp only [h,if_pos rfl,zero_ne_one,decide_False]
    exact .atom (.emit false) _
  · let t := Function.update v i (v i-1)
    have ht : Fits t w := updates_fit hv _ _ ((Nat.sub_le ..).trans_lt (hv i))
    have he : t i = 0 ↔ v i = 1 := by simp [t]; omega
    refine ⟨t,ifZero_changes x w v hv i _ _ ?_⟩
    rw [if_neg h]
    apply (dec_changes x w v hv i).seq
    apply ifZero_changes x w t ht i
    rw [if_congr he rfl rfl]
    by_cases h' : v i = 1
    · simp [h']; exact .atom (.emit true) _
    · simp [h']; exact .atom (.emit false) _

theorem logWidth_size (n : ℕ) : LogGraph.logWidth n = (n+2).size := by
  rw [← BudgetVerify.binaryWidth_eq,BudgetVerify.binaryWidth,if_neg (by omega)]
  rfl

def Correct (p : Code r) (K : ℕ) (f : List Bool → Bool) : Prop :=
  ∀ x, ∃ t, p.Eval (Store.start r x) [f x] t ∧ ∀ i, (t.work i).size ≤ K*LogGraph.logWidth x.length

theorem scalar_code (e : Expr) :
    ∃ (r : ℕ) (p : Code r) (K : ℕ), Correct p K (fun x => e.test (initial x)) := by
  let r := EnvSize+space e
  obtain ⟨C,d,hb⟩ := allowance_poly e
  let K := C.size+d+1
  have hwidth (n : ℕ) : allowance e n < 2 ^ (K*(n+2).size) := by
    have H : allowance e n ≤ C*(n+1)^d := by simpa using hb n 0
    exact (H.trans_lt (pow_wordWidth C d n)).trans_le
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (Nat.le_succ _)))
  obtain ⟨bootCode,hboot⟩ := boot r K (by dsimp [r,EnvSize]; omega) (Nat.succ_pos _)
  obtain ⟨calcCode,hcalc⟩ := compiler e startEnv (r:=r) (by rfl)
  refine ⟨r+10,bootCode ≫ₛ calcCode ≫ₛ answer (reg EnvSize),K,fun x => ?_⟩
  let w := K*(x.length+2).size
  obtain ⟨hf,hB⟩ := hboot x
  have hs : Grid.Register.RSpace.Small (initial x) (need e) x.length := by simp [Grid.Register.RSpace.Small,initial]
  obtain ⟨u,hu,_,hU,hC⟩ := hcalc (initial x) x.length w (atStart r x.length)
    hs (hwidth _) hf (holds_start (by dsimp [r,EnvSize]; omega) x)
  obtain ⟨v,hF⟩ := answer_eval (.start x) w u hu (reg EnvSize)
  rw [hU] at hF
  refine ⟨bank (.start x) w v, hB.seq (hC.seq hF),fun i => ?_⟩
  rw [logWidth_size]
  simp [bank,w]

theorem code_decides {r K : ℕ} {p : Code r} {f : List Bool → Bool} (h : Correct p K f) :
    Decides (fun x => f x = true) := by
  apply finite_decides (capture p)
  · refine ⟨K,fun x s hs i => ?_⟩
    obtain ⟨t,ht,hw⟩ := h x
    exact (step_size (capture p) (reached_before_end p (f x) t ht hs) i).trans (hw i)
  · intro x
    obtain ⟨t,ht,_⟩ := h x
    exact ⟨_,end_reach p x (f x) t ht,end_stops p _ _⟩
  · intro x
    obtain ⟨t,ht,_⟩ := h x
    exact (captures p x (f x) t ht).symm

theorem scalar (e : Expr) : Decides (fun x => e.test (initial x) = true) := by
  obtain ⟨r,p,K,h⟩ := scalar_code e
  exact code_decides (r:=r) (K:=K) (p:=p) h

end Grid.PlainRun
