import Grid.StaticRunQueries

/-! Measured recovery of a static instruction from its control stack.
Only the chosen path is followed, and directory reads return their
indices and movement from the same access. -/
namespace Grid.Physical.Static.Run
open Scan Direct Dispatch Succinct SuccinctCost
variable {a b d B m t : ℕ}

def addressRead (A : Input B d m t) (z : Option (Fin t)) (s : Side) (j : Fin (A.len z s)) : Meter (Fin m) :=
  let r := refRead A.bits (z.map Fin.val) s j.val
  have h : r.value < m := (refRead_value A.bits (z.map Fin.val) s j.val).trans_lt (A.addr z s j).isLt
  ⟨⟨r.value,h⟩,r.reads⟩

@[simp] theorem addressRead_value (A : Input B d m t) (z : Option (Fin t)) (s : Side)
    (j : Fin (A.len z s)) : (addressRead A z s j).value = A.addr z s j := by
  apply Fin.ext
  exact refRead_value ..

theorem addressRead_bound (A : Input B d m t) (h : BoundedPort A.bits) (z : Option (Fin t))
    (s : Side) (j : Fin (A.len z s)) : (addressRead A z s j).reads ≤ 2*A.bits.length :=
  refRead_bound h _ _ _

def childRead (A : Input B d m t) (u : Env a b m t) (p : Script a b) (mark : Mark B) :
    Meter (Option (Focus m t)) :=
  match p,mark with
  | .rows f q,.tick _ _ k =>
    if hk : k.val < t then
      let i : Fin t := ⟨k.val,hk⟩
      let hit := rowRead A i
      let dest := if hit.value then Focus.start (u.bindY i) q else Focus.start u (.bit (ReaderStep.every f))
      ⟨some dest,hit.reads⟩
    else ⟨none,0⟩
  | .refs i s q,.tick _ _ k =>
    let r := i.map u.asSub.y
    let len := lenRead A.bits (r.map Fin.val) s
    if hk : k.val < len.value then
      have hj : k.val < A.len r s := by simpa only [len,lenRead_value,Input.len] using hk
      let z := addressRead A r s ⟨k.val,hj⟩
      ⟨some (Focus.start (u.bindX z.value) q),len.reads+z.reads⟩
    else ⟨none,len.reads⟩
  | _,_ => ⟨child A u p mark,0⟩

theorem childRead_value (A : Input B d m t) (u : Env a b m t) (p : Script a b) (k : Mark B) :
    (childRead A u p k).value = child A u p k := by
  cases p <;> cases k <;> try rfl
  · simp only [childRead,child]
    split
    · rw [rowRead_value]
      split <;> rfl
    · rfl
  · simp only [childRead,child,lenRead_value,Input.len,addressRead_value]
    split <;> rfl

theorem childRead_bound (A : Input B d m t) (h : BoundedPort A.bits) (u : Env a b m t)
    (p : Script a b) (k : Mark B) : (childRead A u p k).reads ≤ queryCap B A.bits.length := by
  have hC : 2*A.bits.length+2*A.bits.length ≤ queryCap B A.bits.length := by
    change 2*A.bits.length+2*A.bits.length ≤ (2+2*B*(B+1))*(2*A.bits.length)
    exact (two_mul _).symm.le.trans (Nat.mul_le_mul_right _ (Nat.le_add_right ..))
  cases p <;> cases k <;> try exact Nat.zero_le _
  · simp only [childRead]
    split
    · exact rowRead_bound A h _
    · exact Nat.zero_le _
  · simp only [childRead]
    split
    · exact (Nat.add_le_add (lenRead_bound h _ _) (addressRead_bound A h _ _ _)).trans hC
    · exact (lenRead_bound h _ _).trans ((Nat.le_add_right ..).trans hC)

def descendRead (A : Input B d m t) (z : Meter (Option (Focus m t))) (k : Mark B) :
    Meter (Option (Focus m t)) :=
  match z.value with
  | none => z
  | some p => let next := childRead A p.env p.script k; ⟨next.value,z.reads+next.reads⟩

theorem descendRead_value (A : Input B d m t) (z : Meter (Option (Focus m t))) (k : Mark B) :
    (descendRead A z k).value = z.value.bind (fun p => down A p k) := by
  unfold descendRead
  cases h : z.value with
  | none => exact h
  | some p => exact childRead_value A p.env p.script k

theorem descendRead_bound (A : Input B d m t) (h : BoundedPort A.bits)
    (z : Meter (Option (Focus m t))) (k : Mark B) :
    (descendRead A z k).reads ≤ z.reads+queryCap B A.bits.length := by
  unfold descendRead
  cases z.value with
  | none => exact Nat.le_add_right _ _
  | some p => exact Nat.add_le_add_left (childRead_bound A h p.env p.script k) _

def locateRead (A : Input B d m t) (q : Focus m t) (s : Stack B) :=
  s.reverse.foldl (descendRead A) ⟨some q,0⟩

theorem locateRead_value (A : Input B d m t) (q : Focus m t) (s : Stack B) :
    (locateRead A q s).value = locate A q s := by
  induction s with
  | nil => rfl
  | cons k s ih =>
    simp only [locateRead,List.reverse_cons,List.foldl_append,List.foldl_cons,List.foldl_nil]
    rw [descendRead_value,← locateRead,ih,locate_cons]

private theorem fold_read_bound (A : Input B d m t) (h : BoundedPort A.bits)
    (z : Meter (Option (Focus m t))) (s : List (Mark B)) :
    (s.foldl (descendRead A) z).reads ≤ z.reads+s.length*queryCap B A.bits.length := by
  induction s generalizing z with
  | nil => simp
  | cons k s ih =>
    simp only [List.foldl_cons,List.length_cons,Nat.succ_mul s.length (queryCap B A.bits.length)]
    exact (ih _).trans ((Nat.add_le_add_right (descendRead_bound A h z k) _).trans_eq (by omega))

theorem locateRead_bound (A : Input B d m t) (h : BoundedPort A.bits) (q : Focus m t) (s : Stack B) :
    (locateRead A q s).reads ≤ s.length*queryCap B A.bits.length := by
  simpa only [locateRead,List.length_reverse,zero_add] using
    fold_read_bound A h ⟨some q,0⟩ s.reverse

end Grid.Physical.Static.Run
