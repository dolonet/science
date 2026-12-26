import Grid.RegisterRuns

/-! A plain procedure can be used as a scalar subexpression. In
particular, nested deterministic scans cannot consume a certificate. -/
namespace Grid.Register
variable {ι κ : Type}
open Physical
open Scan (Engine Fold)
variable {e : Engine}


def Expr.join (b : Bool) (x y : Expr) : Expr :=
  if b then .branch x y (.lit 0) else .branch x (.lit 1) y

theorem Expr.join_eq (b : Bool) (x y : Expr) (s : Store) :
    (join b x y).test s = combine b (x.test s) (y.test s) := by
  cases b <;> by_cases hx : x.eval s = 1 <;> simp [join,test,eval,hx,combine]

def plain : Procedure .plain → Expr
  | .base p => p
  | .flip p => .branch (plain p) (.lit 0) (.lit 1)
  | .fork b p q => Expr.join b (plain p) (plain q)
  | .branch c p q => .branch c (plain p) (plain q)
  | .many a n p =>
    let w := ReaderStep.every a
    let x := (plain p).rename Nat.succ
    .loop n (.lit 1) (.lit w.toNat)
      (.branch (Expr.join w x (.slot 0)) (.lit 1) (.lit 0))

def value (w : Bool) (x : Expr) (s : Store) :=
  iterate (fun j z => (combine w (x.test (s.push j)) (decide (z = 1))).toNat) w.toNat

theorem folded (a : Fold) (x n : Expr) (s : Store) :
    (Expr.loop n (.lit 1) (.lit (ReaderStep.every a).toNat)
      (.branch (Expr.join (ReaderStep.every a) (x.rename Nat.succ) (.slot 0))
        (.lit 1) (.lit 0))).eval s =
      value (ReaderStep.every a) x s (n.eval s) := by
  rw [Expr.eval,Expr.eval,Expr.eval,value]
  congr 2
  funext j z
  let t := (s.push j).push z
  have he : (x.rename Nat.succ).test t = x.test (s.push j) := by
    unfold Expr.test
    rw [x.rename_eq (r:=Nat.succ) (s:=s.push j) (t:=t) ⟨rfl,rfl,fun _ => rfl⟩]
  have ht : (Expr.slot 0).test t = decide (z = 1) := rfl
  rw [← ht,← he,← Expr.join_eq]
  unfold Expr.test
  rw [Expr.eval,Expr.eval,Expr.eval]
  dsimp only [t]
  split <;> rename_i hh <;> simp [hh]

theorem plain_loop (a : Fold) (x : Expr) (s : Store) {n : ℕ} (j : ℕ) (h : j ≤ n) :
    ReaderStep.loop a (fun i : Fin n => ReaderStep.bit (x.test (s.push i.val))) j h =
      (ReaderStep.bit (α:=Bool) (decide (value (ReaderStep.every a) x s j = 1))) := by
  induction j with
  | zero => cases a <;> rfl
  | succ j ih =>
    rw [ReaderStep.loop,ih]
    simp [value,iterate]; rfl

theorem plain_eq (p : Procedure .plain) (s : Store) :
    p.eval s = ReaderStep.bit ((plain p).test s) := by
  cases p with
  | base => rw [Procedure.eval,plain]
  | flip p =>
    have ih := plain_eq p s
    simp only [Procedure.eval,ih,plain,Expr.test,Expr.eval,ReaderStep.bit]
    by_cases h : (plain p).eval s = 1 <;> simp [h] <;> rfl
  | fork b p q =>
    have hp := plain_eq p s
    have hq := plain_eq q s
    simp only [Procedure.eval,hp,hq,plain,Expr.join_eq]; rfl
  | branch c p q =>
    have hp := plain_eq p s
    have hq := plain_eq q s
    simp only [Procedure.eval,plain,hp,hq,Expr.test,Expr.eval]
    split <;> rename_i h <;> simp_all
  | many a n p =>
    have hp := plain_eq p
    simp only [Procedure.eval,plain,hp,plain_loop]
    rw [Expr.test,folded]
termination_by p

theorem Runs.test {C : Context ι} {f : ι → Step} (h : Runs .plain C f) :
    Test C (fun i => (f i []).1) := by
  obtain ⟨p,hp⟩ := h
  refine ⟨.branch (plain p) (.lit 1) (.lit 0),fun i => ?_⟩
  simp only [← hp,plain_eq,ReaderStep.bit,Expr.test,Expr.eval]
  split <;> rename_i h <;> simp [h]

end Grid.Register
