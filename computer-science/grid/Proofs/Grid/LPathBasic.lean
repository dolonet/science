import Grid.LPath

/-! Composition preserves both the input layout and the unread
portion of the witness. The protected budget slot changes monotonically. -/
namespace Grid.LPath
open Closed Closed.Register LBank
open Grid.Register (Expr Procedure)
open Grid.Register.RSpace
open BudgetRun
open Scan (Engine)
variable {r b : ℕ}
open Physical (ReaderStep combine)
variable {v u t : File r} {x y z tail : Stream} {e : Env b}

theorem Keeps.holds (k : Keeps b v u) (h : Safe e) {s} (hs : Holds e s v) :
    Holds e s u :=
  ⟨(k _ e.hs h.size).trans hs.1,(k _ e.hp h.packet).trans hs.2.1,
    fun j => (k _ (e.he j) (h.slot j)).trans (hs.2.2 j)⟩

theorem Effects.before (h : Effects b u t x y) (hs : Same b v u) (hb : 1 < b) :
    Effects b v t x y := by
  refine ⟨fun i hi hn => (h.1 i hi hn).trans (hs i hi),?_⟩
  rw [h.2,show u (budget r) = v (budget r) from hs 1 hb]

theorem Effects.after (h : Effects b v u x y) (hs : Same b u t) (hb : 1 < b) :
    Effects b v t x y :=
  ⟨fun i hi hn => (hs i hi).trans (h.1 i hi hn),(hs 1 hb).trans h.2⟩

theorem Effects.down {a : ℕ} (h : Effects b v u x y) (ha : a ≤ b) :
    Effects a v u x y := ⟨fun i hi => h.1 i (hi.trans_le ha),h.2⟩

theorem Effects.next (h : Effects b v u x y) (hx : x.length ≤ v (budget r))
    (ht : tail = [] ∨ x.length = v (budget r)) (hy : y.length ≤ x.length) :
    y.length ≤ u (budget r) ∧ (tail = [] ∨ y.length = u (budget r)) := by
  rw [h.2]
  exact ⟨by omega,ht.imp_right (fun _ => by omega)⟩

theorem Effects.trans (h : Effects b v u x y) (k : Effects b u t y z)
    (hy : y.length ≤ x.length) (hz : z.length ≤ y.length) : Effects b v t x z := by
  refine ⟨fun i hi hn => (k.1 i hi hn).trans (h.1 i hi hn),?_⟩
  rw [k.2,h.2]; omega

theorem suffix_length {p : Procedure .path} {s : Grid.Register.Store} {w : Stream} :
    (p.eval s w).2.length ≤ w.length := by
  rw [procedure_drop,List.length_drop]; omega

theorem Safe.raise (h : Safe e) {a} (ha : b ≤ a) : Safe (e.raise ha) :=
  ⟨h.room.trans_le ha,h.size,h.packet,h.slot⟩

theorem SmallAll.cut {s m} (h : SmallAll s m) (n) : Small s n m :=
  ⟨h.1,h.2.1,fun i _ => h.2.2 i⟩

theorem SmallAll.bound {s m} (h : SmallAll s m) (p : Expr) : p.eval s ≤ allowance p m :=
  (closed_run _ _ _ (h.cut _)).1

theorem SmallAll.push {s m} (h : SmallAll s m) (p : Expr) {i : ℕ} (hi : i < p.eval s) :
    SmallAll (s.push i) (allowance p m) := by
  have hm := Nat.le_trans (Nat.le_succ m) (allowance_base p m)
  refine ⟨h.1.trans hm,h.2.1.trans hm,fun j => ?_⟩
  cases j with
  | zero => exact hi.le.trans (h.bound p)
  | succ j => exact (h.2.2 j).trans hm

end Grid.LPath
