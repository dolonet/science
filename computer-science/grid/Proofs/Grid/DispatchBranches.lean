import Grid.DispatchRun

/-! Enter each sibling once. The saved first answer is a bit. -/
namespace Grid.Physical.Dispatch
open Finset Succinct SuccinctCost Scan
variable {B i j k m : ℕ} {α : Type}

variable {root : Tree α B} {f : Action α}

theorem good_fork {p q : Tree α B} (w : Bool) (a : Good f root p k) (b : Good f root q k) :
    Good f root (.fork w p q) k := by
  intro r h hr s
  rw [Tree.height] at hr
  have he : locate root (.left w::r) = some p := by rw [locate,h]; rfl
  obtain ⟨c,hc,g⟩ := a _ he (by simp; omega) s
  have ht : locate root (.right w (p.eval f s).1::r) = some q := by rw [locate,h]; rfl
  obtain ⟨d,hd,j⟩ := b _ ht (by simp; omega) (p.eval f s).2
  refine ⟨c+(d+1+1)+1,by rw [Tree.weight]; omega,?_⟩
  apply go (first h f s) (show r.length ≤ k by omega)
  apply g.connect
  apply go rfl (by simp [depth]; omega)
  exact j.connect (one rfl (by simp [depth]; omega) (by simp [depth]; omega))

def iter (r : Stack B) (a : Fold) (v : Bool) : (j : ℕ) → j ≤ B → Control B
  | 0,_ => .ret r v
  | i+1,h => tick (ReaderStep.every a) v i h r

theorem good_sequence (a : Fold) (h : m ≤ B) (p : Fin m → Tree α B)
    (ih : ∀ i, Good f root (p i) k) (r : Stack B)
    (e : locate root r = some (.many a h p))
    (hr : r.length+(Tree.many a h p).height ≤ k)
    (j : ℕ) (hj : j ≤ m) (v : Bool) (s : List Bool) :
    let t := Wire.sweep a (fun i => (p i).eval f) j hj v s
    Run f root k (iter r a v j (hj.trans h),s)
      (2*ReaderStep.cnt (fun i => (p i).weight) j hj) (.ret r t.1,t.2) := by
  induction j generalizing v s with
  | zero =>
    rw [Tree.height] at hr
    exact Run.here _ (show r.length ≤ k by omega)
  | succ j ind =>
    let w := ReaderStep.every a
    let x := p ⟨j,hj⟩
    let b := Mark.tick w v (⟨j,hj.trans h⟩ : Fin B)
    have hl : locate root (b::r) = some x := by
      rw [locate,e]
      change down (.many a h p) (.tick w v ⟨j,hj.trans h⟩) = _
      change (if hj' : j < m then some (p ⟨j,hj'⟩) else none) = some x
      exact dif_pos (show j < m from hj)
    have hu : x.height ≤ univ.sup (fun i => (p i).height) :=
      Finset.le_sup (f:=fun i => (p i).height) (mem_univ (⟨j,hj⟩ : Fin m))
    dsimp only [x] at hu
    rw [Tree.height] at hr
    obtain ⟨c,hc,g⟩ := ih _ _ hl (by simp; omega) s
    let u := x.eval f s
    have ht := ind (Nat.le_of_succ_le hj) (combine w v u.1) u.2
    have hm : step f root (.ret (b::r) u.1,u.2) =
        (iter r a (combine w v u.1) j ((Nat.le_of_succ_le hj).trans h),u.2) := by
      cases j <;> rfl
    have H := g.connect (go hm (by simp [depth]; omega) ht)
    simp only [ReaderStep.cnt,Wire.sweep]
    rw [show 2*((p ⟨j,hj⟩).weight+ReaderStep.cnt (fun i => (p i).weight) j (Nat.le_of_succ_le hj)) =
      c+(2*ReaderStep.cnt (fun i => (p i).weight) j (Nat.le_of_succ_le hj)+1) by omega]
    exact H

end Grid.Physical.Dispatch
