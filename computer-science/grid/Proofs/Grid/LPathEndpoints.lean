import Grid.LPathEnds

/-! Compile each expression in a fresh frame, then test the final
accumulator in the original environment with one extra binding. -/
namespace Grid.LPath
open Closed Closed.Register LBank
open Grid.Register (Expr Procedure)
open Grid.Register.RSpace
open BudgetRun
open Scan (Engine)
variable {r b : ℕ}
open Physical (ReaderStep combine)
variable {v u t : File r} {x y z tail : Stream} {e : Env b}

open Closed.Macro

theorem prepares : Prepares := by
  intro n pad ruler cap a r b e hr
  dsimp only [preSpace] at hr
  obtain ⟨c1,hc1⟩ := LBank.compiler n (r:=r) (e.raise (d:=b+1) (by omega)) (by omega)
  obtain ⟨c2,hc2⟩ := LBank.compiler pad (r:=r) (e.raise (d:=b+2) (by omega)) (by omega)
  obtain ⟨c3,hc3⟩ := LBank.compiler (rulerWord ruler) (r:=r) (e.raise (d:=b+3) (by omega)) (by omega)
  obtain ⟨c4,hc4⟩ := LBank.compiler cap (r:=r) (e.raise (d:=b+4) (by omega)) (by omega)
  obtain ⟨c5,hc5⟩ := LBank.compiler a (r:=r) (e.raise (d:=b+5) (by omega)) (by omega)
  refine ⟨c1 ≫ₛ c2 ≫ₛ c3 ≫ₛ c4 ≫ₛ c5,fun s m w v hs h hv he => ?_⟩
  dsimp only [preBound] at h
  obtain ⟨v1,hv1,s1,o1,h1⟩ := hc1 s m w v (hs.cut _) (by omega) hv
    (he.raise _)
  have ss1 := s1
  obtain ⟨v2,hv2,s2,o2,h2⟩ := hc2 s m w v1 (hs.cut _) (by omega) hv1
    ((he.same (ss1.down (by omega))).raise _)
  have ss2 := ss1.trans (s2.down (by omega))
  obtain ⟨v3,hv3,s3,o3,h3⟩ := hc3 s m w v2 (hs.cut _) (by omega) hv2
    ((he.same (ss2.down (by omega))).raise _)
  have ss3 := ss2.trans (s3.down (by omega))
  obtain ⟨v4,hv4,s4,o4,h4⟩ := hc4 s m w v3 (hs.cut _) (by omega) hv3
    ((he.same (ss3.down (by omega))).raise _)
  have ss4 := ss3.trans (s4.down (by omega))
  obtain ⟨v5,hv5,s5,o5,h5⟩ := hc5 s m w v4 (hs.cut _) (by omega) hv4
    ((he.same (ss4.down (by omega))).raise _)
  have ss5 := ss4.trans (s5.down (by omega))
  refine ⟨v5,hv5,ss5,?_,?_,?_,?_,o5,h1.seq (h2.seq (h3.seq (h4.seq h5)))⟩
  · rw [s5 _ (by omega),s4 _ (by omega),s3 _ (by omega),s2 _ (by omega),o1]
  · rw [s5 _ (by omega),s4 _ (by omega),s3 _ (by omega),o2]
  · rw [s5 _ (by omega),s4 _ (by omega),o3]; rfl
  · rw [s5 _ (by omega),o4]

def acceptingEnv (e : Env b) : Env (b+11) :=
  ⟨e.size,e.packet,(fun i => Nat.casesOn i (b+5) e.slot),
    by have := e.hs; omega,by have := e.hp; omega,by
      intro i
      cases i with
      | zero => change b+5 < b+11; omega
      | succ i => exact (e.he i).trans_le (by omega)⟩

theorem finishes : Finishes := by
  intro accept r b e hr
  have hb : b+11 < r := by dsimp only [space] at hr; omega
  obtain ⟨c,hc⟩ := LBank.compiler (flag accept) (r:=r) (acceptingEnv e) hr
  refine ⟨c ≫ₛ copyLimited (reg (b+11)) (reg b),fun s m w v hs hseed h hv he => ?_⟩
  let t := s.push (v (reg (b+5)))
  have ht : SmallAll t m := by
    refine ⟨hs.1,hs.2.1,fun j => ?_⟩
    cases j with
    | zero => exact hseed
    | succ i => exact hs.2.2 i
  have he' : Holds (acceptingEnv e) t v := by
    refine ⟨he.1,he.2.1,fun j => ?_⟩
    cases j with
    | zero => rfl
    | succ i => exact he.2.2 i
  obtain ⟨u,hu,su,ou,eu⟩ := hc t m w v (ht.cut _) h hv he'
  rw [flag_eq] at ou
  exact Writes.take hu (by omega : b < r) (su.down (by omega)) eu
    (reg_ne hb (by omega) (by omega)) ou

end Grid.LPath
