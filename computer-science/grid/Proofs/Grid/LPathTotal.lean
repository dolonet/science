import Grid.LPathInit

/-! A closed computation for every physical input and any sequence
of choices. Requests beyond the cap cannot inspect another bit. -/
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
open Grid.Register (initial)
open Physical.Wire (certificateLimit)

def answer (p : Procedure .path) (g : ℕ) (x w : Stream) :=
  (p.eval (initial x) (w.take (certificateLimit x.length g))).1

def Total (p : Procedure .path) (g : ℕ) (c : Prog r) (test : Closed.Test (r+10)) :=
  ∃ K : ℕ, ∀ x w : Stream, ∃ t tail, Choice.Eval c (Store.start _ x) w t tail ∧
    test.eval t = answer p g x w ∧ ∀ i, (t.work i).size ≤ K*LogGraph.logWidth x.length

theorem on_bank {p : Procedure .path} (g : ℕ) {A : ℕ → ℕ} (a : ℕ)
    (hsize : ∀ n : ℕ, A n + allowance (cap g) n < 2 ^ width a n)
    (hr : 3 < r) {init : LBank.Script r} (hi : Compiles (cap g) startEnv init)
    {c : Prog r} (hc : Tracks p startEnv A c) (x w : Stream) :
    let k := width a x.length
    Fits (atStart r x.length) k →
    ∃ t tail, Choice.Eval (.seq (.deterministic init)
      (.seq (.deterministic (copyLimited (reg 3) (budget r))) c))
        (bank (.start x) k (atStart r x.length)) w t tail ∧
      (Closed.Test.bit (.work (reg 3))).eval t = answer p g x w ∧ ∀ i, (t.work i).size ≤ k := by
  intro k hv
  have sm := init_small x
  have h := hsize x.length
  have ha : allowance (cap g) x.length < 2^k := (Nat.le_add_left ..).trans_lt h
  have hw := positive ha
  have he := init_holds hr x
  obtain ⟨z,hz,sz,oz,ez⟩ := hi (initial x) _ _ _ (sm.cut _) ha hv he
  rw [cap_eval] at oz
  let v := Function.update z (budget r) (z (reg 3))
  have hcap : v (budget r) = certificateLimit x.length g := by simp [v,oz]
  have hfit : Fits v k := updates_fit hz _ _ (hz _)
  have changeBudget : Keeps 3 z v := by
    intro i hi hn
    simp [v,budget,reg_ne (hi.trans hr) (show 1 < r by omega) hn]
  have he' := changeBudget.holds safe (he.same sz)
  let bound := certificateLimit x.length g
  have hlen : (w.take bound).length ≤ v (budget r) := by rw [hcap]; exact List.length_take_le ..
  have htail : w.drop bound = [] ∨ (w.take bound).length = v (budget r) := by
    rw [hcap,List.length_take]
    by_cases h : w.length ≤ bound
    · exact .inl (List.drop_eq_nil_of_le h)
    · exact .inr (min_eq_left (le_of_not_ge h))
  obtain ⟨u,_,_,ou,eu⟩ := hc (initial x) _ _ _ _ _ sm ((Nat.le_add_right ..).trans_lt h)
    hfit he' hlen htail
  rw [List.take_append_drop] at eu
  have hn := reg_ne hr (show 1 < r by omega) (by omega)
  exact ⟨_,_,.seq (.det ez) (.seq (.det (copy_changes _ _ z hn)) eu),
    flag_bit _ _ _ _ _ hw ou,fun i => by simp [bank]⟩

theorem total {p : Procedure .path} (hp : Built p) (g : ℕ) :
    ∃ r, ∃ c : Prog r, ∃ test, Total p g c test := by
  obtain ⟨l,A,hA,H⟩ := hp
  obtain ⟨a,ha,hs⟩ := size_choice hA g
  let r := 4 + space (cap g) + l
  have hr : 3 < r := by dsimp only [r]; omega
  obtain ⟨q,hq⟩ := boot r a (by omega) ha
  obtain ⟨init,hi⟩ := LBank.compiler (cap g) (r:=r) startEnv (by dsimp only [r]; omega)
  obtain ⟨c,hc⟩ := H (r:=r) startEnv safe (by dsimp only [r]; omega)
  refine ⟨r,.seq (.deterministic q) (.seq (.deterministic init)
      (.seq (.deterministic (copyLimited (reg 3) (budget r))) c)),
    .bit (.work (reg 3)),a,fun x w => ?_⟩
  obtain ⟨hv,he⟩ := hq x
  obtain ⟨t,tail,ht,htest,hk⟩ := on_bank g a hs hr hi hc x w hv
  exact ⟨t,tail,.seq (.det he) ht,htest,by rw [Closed.Graph.width_size]; exact hk⟩

end Grid.LPath
