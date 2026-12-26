import Grid.LPathEnds
import Grid.RSpacePathCountdown

/-! Polynomial scalar bounds for the original environment, the current
packet, the capped accumulator, and the final test. -/
namespace Grid.LPath
open LBank BudgetRun
open Grid.Register (Expr Store packet scan)
open Grid.Register.RSpace
variable {b r : ℕ}

def packetEnv (e : Env b) : Env (b+11) :=
  ⟨e.size,b+6,fun i => Nat.casesOn i (b+7) (fun j => Nat.casesOn j (b+5) e.slot),
    e.hs.trans_le (by omega),by omega,by
      intro i
      cases i with
      | zero => change b+7 < b+11; omega
      | succ i =>
        cases i with
        | zero => change b+5 < b+11; omega
        | succ i => exact (e.he i).trans_le (by omega)⟩

theorem holds_packet {e : Env b} {s : Store} {v : File r} {a : ℕ} {x : Stream}
    (he : Holds e s v) (ha : v (reg (b+5)) = a) (hv : v (reg (b+6)) = CircuitTape.littleValue x)
    (hl : v (reg (b+7)) = x.length) : Holds (packetEnv e) (packet s a x) v := by
  refine ⟨he.1,hv,fun j => ?_⟩
  cases j with
  | zero => exact hl
  | succ j => cases j with
    | zero => exact ha
    | succ j => exact he.2.2 j

theorem small_packet {s : Store} {m M a : ℕ} {x : Stream}
    (hs : SmallAll s m) (hm : m ≤ M) (ha : a ≤ M) (hx : x.length ≤ M) :
    SmallAll (packet s a x) M := by
  refine ⟨hs.1.trans hm,hx,fun j => ?_⟩
  cases j with
  | zero => exact hx
  | succ j => cases j with
    | zero => exact ha
    | succ j => exact (hs.2.2 j).trans hm

theorem pow_packet (n : ℕ) : 2^(CircuitRun.binarySize n+2) ≤ 8*(n+1) := by
  rw [CircuitRun.binarySize_spec,pow_add]
  change 2^n.size*4 ≤ 8*(n+1)
  by_cases hn : n = 0
  · subst n; decide
  have hs : 0 < n.size := Nat.size_pos.mpr (Nat.pos_of_ne_zero hn)
  have he : n.size-1+1 = n.size := by omega
  have hb : 2^(n.size-1) ≤ n := by
    by_contra hb
    have H := Nat.size_le.mpr (show n < 2^(n.size-1) from by omega)
    omega
  rw [← he,pow_succ]
  omega

def stageSize (ruler cap a : Expr) (m : ℕ) :=
  m + 8*(allowance ruler m+1) + allowance cap m + allowance a m

theorem stageSize_poly (ruler cap a : Expr) : HasBound (fun m _ => stageSize ruler cap a m) :=
  bound_add (bound_add (bound_add bound_first (bound_mul (bound_const 8)
    (bound_add (allowance_poly ruler) (bound_const 1)))) (allowance_poly cap)) (allowance_poly a)

theorem stageSize_width {s : Store} {m : ℕ} (hs : SmallAll s m) (ruler cap a : Expr) :
    2^(CircuitRun.binarySize (ruler.eval s)+2) ≤ stageSize ruler cap a m := by
  have hp := pow_packet (ruler.eval s)
  have hr := hs.bound ruler
  unfold stageSize
  omega

theorem stageSize_room (ruler cap a : Expr) (m : ℕ) : m ≤ stageSize ruler cap a m := by
  unfold stageSize; omega

def pathCap (n pad ruler cap a body accept : Expr) (m : ℕ) : ℕ :=
  let M := stageSize ruler cap a m
  1 + M + preBound n pad ruler cap a m + allowance body M + allowance (flag accept) M

theorem pathCap_poly (n pad ruler cap a body accept : Expr) :
    HasBound (fun m _ => pathCap n pad ruler cap a body accept m) :=
  bound_add (bound_add (bound_add (bound_add (bound_const 1) hM)
    (preBound_poly n pad ruler cap a)) (bound_comp (allowance_poly body) hM))
    (bound_comp (allowance_poly (flag accept)) hM)
  where hM := stageSize_poly ruler cap a

theorem pass_scan (s : Store) (p : Expr) (width cap j a : ℕ) (x : Stream) :
    pass (fun v w => (min cap (p.eval (packet s v (w.take width))),w.drop width)) j a x =
      scan s p width cap j a x := by
  induction j generalizing a x with
  | zero => rfl
  | succ _ ih => exact ih _ _

theorem pass_pad (width j a : ℕ) (x : Stream) :
    pass (fun (v : ℕ) (w : Stream) => (v,w.drop width)) j a x = (a,x.drop (width*j)) := by
  induction j generalizing x with
  | zero => simp [pass]
  | succ j ih =>
    simp only [pass,ih,List.drop_drop,Nat.mul_succ]

end Grid.LPath
