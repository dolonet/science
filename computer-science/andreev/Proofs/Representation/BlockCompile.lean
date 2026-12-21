import BlockAddress

namespace Andreev.Unroll

open Andreev.Network DG285.Grid

variable {A : Type} {n r g j : ℕ}

abbrev Library (A : Type) (g : ℕ) := ((A → Bool) → Bool) → Block A g

def translate (hg : 0 < g) {t : ℕ} (a : A → Fin (n+1+t)) (i : Fin g)
    (e : j = atGate n g t i.val) : Instruction A i.val → Node n j
  | .constant b => .constant b
  | .port b => .unary ⟨wire n g (a b).val,by
      rw [e]
      exact lt_of_lt_of_le (wire_lt hg (a b).isLt) (Nat.le_add_right _ _)⟩ id
  | .binary l r f =>
    .binary ⟨atGate n g t l.val,by rw [e]; exact Nat.add_lt_add_left l.isLt _⟩
      ⟨atGate n g t r.val,by rw [e]; exact Nat.add_lt_add_left r.isLt _⟩ f

theorem translate_noninput (hg : 0 < g) {t : ℕ} (a : A → Fin (n+1+t)) (i : Fin g)
    (e : j = atGate n g t i.val) (c : Instruction A i.val) (b : Fin n) :
    translate hg a i e c ≠ .input b := by
  cases c <;> simp [translate]

variable (B : Library A g) (hg : 0 < g) (p : Program A n r)

def emit (v : Fin (total n g r)) : Node n v.val :=
  if h : v.val < n then .input ⟨v.val,h⟩
  else if h' : v.val = n then .constant false
  else
    let t := (⟨whichBlock n g v.val, whichBlock_lt hg (by omega) v.isLt⟩ : Fin r)
    let i := (⟨withinBlock n g v.val, Nat.mod_lt _ hg⟩ : Fin g)
    translate hg (p.ports t) i (recover_address g (by omega)) (B (p.table t) i)

theorem emit_gate (v : Fin (total n g r)) (t : Fin r) (i : Fin g)
    (e : v.val = atGate n g t.val i.val) :
    emit B hg p v = translate hg (p.ports t) i e (B (p.table t) i) := by
  have h : n < v.val := by
    rw [e]
    exact lt_of_lt_of_le (Nat.lt_succ_self _)
      ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  have a : whichBlock n g v.val = t.val := by rw [e]; exact (atGate_parts n t.val i).1
  have b : withinBlock n g v.val = i.val := by rw [e]; exact (atGate_parts n t.val i).2
  have et : (⟨whichBlock n g v.val,whichBlock_lt hg h v.isLt⟩ : Fin r) = t := Fin.ext a
  have ei : (⟨withinBlock n g v.val,Nat.mod_lt _ hg⟩ : Fin g) = i := Fin.ext b
  subst t
  subst i
  simp only [emit, dif_neg (not_lt_of_ge h.le),dif_neg h.ne']

def compile : RawCircuit n (total n g r) where
  node := emit B hg p
  input a := ⟨a.val, a.isLt.trans_le ((Nat.le_succ n).trans (Nat.le_add_right _ _))⟩
  input_node a := by simp [emit,a.isLt]
  node_input v a := by
    unfold emit
    split
    · intro he
      simp only [Node.input.injEq] at he
      have ee := congrArg Fin.val he
      exact Fin.ext ee
    · split
      · intro he
        cases he
      · exact fun he => (translate_noninput hg _ _ _ _ a he).elim
  output := ⟨total n g r - 1, by
    have h : 0 < total n g r := lt_of_lt_of_le (Nat.succ_pos n) (Nat.le_add_right _ _)
    omega⟩

#print axioms translate_noninput
#print axioms emit_gate
#print axioms compile

end Andreev.Unroll
