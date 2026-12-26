import Grid.RSpaceExact

/-! Only the indices occurring in the program, adjusted for bound loop
registers, need to be materialized from the caller's store. -/
namespace Grid.Register.RSpace

def Agree (s t : Store) (n : ℕ) : Prop :=
  s.input = t.input ∧ s.vector = t.vector ∧ ∀ j < n, s.slot j = t.slot j

theorem Agree.cut {s t : Store} {n m : ℕ} (h : Agree s t n) (hm : m ≤ n) : Agree s t m :=
  ⟨h.1,h.2.1,fun j hj => h.2.2 j (hj.trans_le hm)⟩

theorem Agree.push {s t : Store} {n v : ℕ} (h : Agree s t n) : Agree (s.push v) (t.push v) (n+1) := by
  refine ⟨h.1,h.2.1,?_⟩
  intro j hj
  cases j with
  | zero => rfl
  | succ j => exact h.2.2 j (by omega)

theorem eval_congr (e : Expr) {s t : Store} (h : Agree s t (need e)) : e.eval s = e.eval t := by
  induction e generalizing s t with
  | lit => rfl
  | slot j => exact h.2.2 j (by simp [need])
  | length => exact congrArg List.length h.1
  | input p ih => simp only [Expr.eval,ih h,h.1]
  | peek p ih => simp only [Expr.eval,ih h,h.2.1]
  | digits p ih => simp only [Expr.eval,ih h]
  | op _ p q hp hq =>
    rw [Expr.eval,Expr.eval,hp (h.cut (le_max_left ..)), hq (h.cut (le_max_right ..))]
  | branch p q r hp hq hr =>
    rw [Expr.eval,Expr.eval,hp (h.cut (le_max_left ..)),hq (h.cut ((le_max_left ..).trans (le_max_right ..))),
      hr (h.cut ((le_max_right ..).trans (le_max_right ..)))]
  | loop n b a p hn hb ha hp =>
    have he : need p-2 ≤ need (.loop n b a p) :=
      (le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..))
    rw [Expr.eval,Expr.eval,hn (h.cut (le_max_left ..)),hb (h.cut ((le_max_left ..).trans (le_max_right ..))),
      ha (h.cut ((le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..))))]
    have modes : (fun i z => min (b.eval t) (p.eval ((s.push i).push z))) =
        (fun i z => min (b.eval t) (p.eval ((t.push i).push z))) := by
      funext i z
      have H : Agree ((s.push i).push z) ((t.push i).push z) (need p) :=
        ((h.cut he).push.push).cut (by omega)
      rw [hp H]
    rw [modes]

def Input.from (s : Store) : Input := ⟨s.input,s.vector⟩

def snapshot (s : Store) (n : ℕ) : Bank := List.ofFn fun j : Fin n => s.slot j.val

theorem snapshot_len (s : Store) (n : ℕ) : (snapshot s n).length = n := by simp [snapshot]

theorem snapshot_agree (s : Store) (n : ℕ) : Agree ((Input.from s).store (snapshot s n)) s n := by
  refine ⟨rfl,rfl,?_⟩
  intro j hj
  have h : j < (snapshot s n).length := by simpa [snapshot] using hj
  change ((snapshot s n).get? j).getD 0 = s.slot j
  rw [List.get?_eq_get h,Option.getD_some]
  unfold snapshot
  rw [List.get_ofFn]
  rfl

theorem snapshot_bound {s : Store} {n m : ℕ} (h : Small s n m) : Bounded (snapshot s n) m := by
  intro v hv
  obtain ⟨j,rfl⟩ := (List.mem_ofFn _ _).mp hv
  exact h.2.2 j.val j.isLt

theorem closed_run (e : Expr) (s : Store) (m : ℕ) (h : Small s (need e) m) :
    e.eval s ≤ allowance e m ∧ ∃ n ≤ allowance e m,
      Trace (Input.from s) (allowance e m) (room (depth e) (need e)) n
        (enter e (snapshot s (need e)) []) (ret (e.eval s) []) ∧
      run (Input.from s) (allowance e m) (enter e (snapshot s (need e)) []) = some (e.eval s) := by
  obtain ⟨hx,n,hn,H,he⟩ := run_exact e (Input.from s) (snapshot s (need e)) m ⟨h.1,h.2.1⟩
    (snapshot_bound h)
  rw [eval_congr e (snapshot_agree s _)] at hx H he
  rw [snapshot_len] at H
  exact ⟨hx,n,hn,H,he⟩

end Grid.Register.RSpace
