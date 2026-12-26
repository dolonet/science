import Grid.LBank

/-! Register frames and the preserved prefix of an assignment. -/
namespace Grid.LBank
open Closed Code Closed.Register Closed.Macro
open Grid.Register (Expr Op)
open Grid.Register.RSpace (Small allowance need depth allowance_base)
variable {r b : ℕ}

theorem reg_val {i : ℕ} (h : i < r) : (reg (r:=r) i).val = i+10 := by
  simp [reg,h]

theorem reg_ne {i j : ℕ} (hi : i < r) (hj : j < r) (h : i ≠ j) :
    reg (r:=r) i ≠ reg j := by
  intro e
  have he := congrArg Fin.val e
  rw [reg_val hi,reg_val hj] at he
  omega

theorem Same.refl (b : ℕ) (v : File r) : Same b v v := fun _ _ => rfl

theorem Same.trans {v u t : File r} (h : Same b v u) (k : Same b u t) : Same b v t :=
  fun i hi => (k i hi).trans (h i hi)

theorem Same.down {v u : File r} {a : ℕ} (h : Same b v u) (ha : a ≤ b) : Same a v u :=
  fun i hi => h i (by omega)

theorem Same.write (v : File r) {i : ℕ} (hi : i < r) (hb : b ≤ i) (n : ℕ) :
    Same b v (Function.update v (reg i) n) :=
  by intro j hj; simp [reg_ne (show j < r by omega) hi (by omega)]

theorem Holds.same {e : Env b} {s : Grid.Register.Store} {v u : File r}
    (h : Holds e s v) (k : Same b v u) : Holds e s u :=
  ⟨(k _ e.hs).trans h.1,(k _ e.hp).trans h.2.1,fun i => (k _ (e.he i)).trans (h.2.2 i)⟩

def Env.raise (e : Env b) {d : ℕ} (h : b ≤ d) : Env d :=
  ⟨e.size,e.packet,e.slot,e.hs.trans_le h,e.hp.trans_le h,fun i => (e.he i).trans_le h⟩

theorem Holds.raise {e : Env b} {s : Grid.Register.Store} {v : File r}
    (h : Holds e s v) {d : ℕ} (hd : b ≤ d) : Holds (e.raise hd) s v := h

def tmp (i : Fin 9) : Fin (r+10) := ⟨i.val,by omega⟩

theorem tmp_inj : Function.Injective (tmp (r:=r)) := fun _ _ h => Fin.ext (congrArg (@Fin.val (r+10)) h)

theorem reg_tmp (i : ℕ) (j : Fin 9) : reg (r:=r) i ≠ tmp j := by
  intro h
  have hh := congrArg Fin.val h
  unfold reg tmp at hh
  split at hh <;> dsimp only at hh <;> omega

end Grid.LBank
