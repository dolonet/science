import Grid.DispatchMachine

/-! Exact step counts with a depth invariant at every transition. -/
namespace Grid.Physical.Dispatch
open Finset Succinct SuccinctCost Scan
variable {B i j k m : ℕ} {α : Type}

inductive Run (f : Action α) (root : Tree α B) (k : ℕ) :
    Machine B → ℕ → Machine B → Prop
  | here (a) (h : depth a.1 ≤ k) : Run f root k a 0 a
  | next {a b t} (h : depth a.1 ≤ k) (p : Run f root k (step f root a) t b) :
      Run f root k a (t+1) b

variable {root : Tree α B} {f : Action α} {x y z : Machine B}

theorem Run.connect (a : Run f root k x i y) (b : Run f root k y j z) :
    Run f root k x (i+j) z := by
  induction a with
  | here => simpa
  | next h _ ih => rw [Nat.succ_add]; exact .next h (ih b)

theorem Run.value (a : Run f root k x i y) : drive f root i x = y := by
  induction a with
  | here => rfl
  | next _ _ ih => exact ih

theorem Run.peak (a : Run f root k x i y) (hj : j ≤ i) :
    depth (drive f root j x).1 ≤ k := by
  induction a generalizing j with
  | here _ h =>
    obtain rfl := Nat.eq_zero_of_le_zero hj
    exact h
  | next h _ ih =>
    cases j with
    | zero => exact h
    | succ j => exact ih (Nat.le_of_succ_le_succ hj)

theorem one {x y : Machine B} (h : step f root x = y)
    (hx : depth x.1 ≤ k) (hy : depth y.1 ≤ k) : Run f root k x 1 y := by
  rw [← h] at *
  exact .next hx (.here _ hy)

theorem first {t : Tree α B} {r : Stack B} (h : locate root r = some t)
    (f : Action α) (s : List Bool) :
    step f root (.enter r,s) = enter f r s t := by simp [step,h]

theorem go {x y : Machine B} (h : step f root x = z)
    (hx : depth x.1 ≤ k) (p : Run f root k z i y) :
    Run f root k x (i+1) y := by
  subst z
  exact .next hx p

def Good (f : Action α) (root t : Tree α B) (k : ℕ) :=
  ∀ (r : Stack B), locate root r = some t → r.length+t.height ≤ k →
    ∀ s, ∃ c, c+1 = 2*t.weight ∧
      Run f root k (.enter r,s) c (.ret r (t.eval f s).1,(t.eval f s).2)

theorem good_leaf (f : Action α) (root : Tree α B) (a : α) (k : ℕ) :
    Good f root (.leaf a) k := by
  intro r h hr s
  rw [Tree.height] at hr
  exact ⟨1,rfl,one (first h f s) (by change r.length ≤ k; omega)
    (by change r.length ≤ k; omega)⟩

theorem good_flip {t : Tree α B} (a : Good f root t k) : Good f root (.flip t) k := by
  intro r h hr s
  rw [Tree.height] at hr
  have he : locate root (.neg::r) = some t := by rw [locate,h]; rfl
  obtain ⟨c,hc,g⟩ := a _ he (by simp; omega) s
  refine ⟨c+1+1,by rw [Tree.weight]; omega,?_⟩
  apply go (first h f s) (show r.length ≤ k by omega)
  exact g.connect (one rfl (by simp [depth]; omega) (by simp [depth]; omega))

end Grid.Physical.Dispatch
