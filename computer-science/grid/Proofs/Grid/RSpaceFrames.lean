import Grid.RSpaceMachine

/-! Count the work words in continuation frames. A nested call retains
at most one copy of its caller's finite bank, three scalar loop values,
and the fixed control point. Control syntax can be coded in the state
set of the fixed program. -/
namespace Grid.Register.RSpace

def saved (k : List Frame) : List ℕ := (k.map scalars).join

def Bounded (b : List ℕ) (m : ℕ) : Prop := ∀ n ∈ b, n ≤ m

theorem Bounded.raise {b : List ℕ} {m n : ℕ} (h : Bounded b m) (hm : m ≤ n) : Bounded b n :=
  fun v hv => (h v hv).trans hm

theorem Bounded.push {b : List ℕ} {m v : ℕ} (h : Bounded b m) (hv : v ≤ m) : Bounded (v::b) m := by
  intro x hx
  rcases List.mem_cons.mp hx with he|hx
  · exact he.symm ▸ hv
  · exact h x hx

theorem Bounded.append {a b : List ℕ} {m : ℕ} (h : Bounded a m) (g : Bounded b m) :
    Bounded (a++b) m := by
  intro v hv; rcases List.mem_append.mp hv with hv|hv
  · exact h v hv
  · exact g v hv

theorem Bounded.one {v m : ℕ} (h : v ≤ m) : Bounded [v] m :=
  Bounded.push (fun _ hx => False.elim (List.not_mem_nil _ hx)) h

theorem Bounded.read {b : Bank} {m : ℕ} (h : Bounded b m) (j : ℕ) : (b.get? j).getD 0 ≤ m := by
  induction b generalizing j with
  | nil => simp
  | cons v b ih =>
    cases j with
    | zero => exact h v (by simp)
    | succ j => exact ih (fun x hx => h x (List.mem_cons_of_mem _ hx)) j

def room (d n : ℕ) : ℕ := (d+1)*(n+2*d+3)

theorem room_mono {d e n p : ℕ} (hd : d ≤ e) (hn : n ≤ p) : room d n ≤ room e p := by
  unfold room
  apply Nat.mul_le_mul (by omega)
  omega

theorem room_bank (d n : ℕ) : n ≤ room d n := by
  unfold room
  exact (by omega : n ≤ n+2*d+3).trans (Nat.le_mul_of_pos_left _ (by omega))

theorem room_one (d n : ℕ) : 1 ≤ room d n := by
  unfold room
  exact (by omega : 1 ≤ n+2*d+3).trans (Nat.le_mul_of_pos_left _ (by omega))

theorem room_call {d e n b f : ℕ} (hd : d+1 ≤ e) (hb : b ≤ n+2) (hf : f ≤ n+3) :
    room d b+f ≤ room e n := by
  apply le_trans (Nat.add_le_add (room_mono le_rfl hb) hf)
  apply le_trans _ (room_mono hd le_rfl)
  have he : n+2+2*d+3 = n+2*(d+1)+3 := by omega
  unfold room
  rw [he,Nat.succ_mul (d+1)]
  omega

theorem saved_push {k : List Frame} {f : Frame} {m : ℕ}
    (h : Bounded (saved k) m) (hf : Bounded (scalars f) m) : Bounded (saved (f::k)) m := hf.append h

theorem enter_within {p : Expr} {b : Bank} {k : List Frame} {d m : ℕ}
    (h : Bounded b m) (hk : Bounded (saved k) m) :
    Within m (room d b.length+(saved k).length) (enter p b k) := by
  refine ⟨?_,h.append hk⟩
  change (b++saved k).length ≤ _
  rw [List.length_append]
  exact Nat.add_le_add_right (room_bank _ _) _

theorem ret_within {v n d m : ℕ} {k : List Frame} (h : v ≤ m) (hk : Bounded (saved k) m) :
    Within m (room d n+(saved k).length) (ret v k) := by
  refine ⟨?_,(Bounded.one h).append hk⟩
  change ([v]++saved k).length ≤ _
  rw [List.length_append]
  exact Nat.add_le_add_right (room_one _ _) _

theorem call_space {p : Expr} {d n : ℕ} {args : Bank} {f : Frame} {k : List Frame}
    (hd : depth p+1 ≤ d) (ha : args.length ≤ n+2) (hf : (scalars f).length ≤ n+3) :
    room (depth p) args.length+(saved (f::k)).length ≤ room d n+(saved k).length := by
  change _+(scalars f++saved k).length ≤ _
  rw [List.length_append,← Nat.add_assoc]
  exact Nat.add_le_add_right (room_call hd ha hf) _

theorem return_step {I : Input} {v n d cap : ℕ} {f : Frame} {k : List Frame} {t : Configuration}
    (hv : v ≤ cap) (hk : Bounded (saved (f::k)) cap) (hf : (scalars f).length ≤ n+3)
    (hd : 1 ≤ d) (he : transition I (ret v (f::k)) = some t)
    (ht : Within cap (room d n+(saved k).length) t) :
    Trace I cap (room d n+(saved k).length) 1 (ret v (f::k)) t := by
  refine .step ⟨?_,(Bounded.one hv).append hk⟩ he (.here ht)
  change ([v]++(scalars f++saved k)).length ≤ _
  rw [List.length_append,List.length_append,← Nat.add_assoc]
  apply Nat.add_le_add_right
  have H := room_call (d:=0) (e:=d) (b:=0) hd (by omega : 0 ≤ n+2) hf
  have H' : 1 ≤ room 0 0 := room_one ..
  have HS : 1+(scalars f).length ≤ room 0 0+(scalars f).length := Nat.add_le_add_right H' _
  exact HS.trans H

end Grid.Register.RSpace
