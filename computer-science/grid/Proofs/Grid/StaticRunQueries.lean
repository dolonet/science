import Grid.StaticRunPort

/-! Port reads for loop guards and signed-width leaves. Reading a
reference for validity and reading one for counting use the same
numbered cursor interface. -/
namespace Grid.Physical.Static.Run
open Scan Direct Dispatch Succinct SuccinctCost
variable {d B m t : ℕ}

def rowRead (A : Input B d m t) (i : Fin t) : Meter Bool :=
  let p := lenRead A.bits (some i.val) .pos
  let q := lenRead A.bits (some i.val) .neg
  disjointRead (refRead A.bits (some i.val) .pos) (refRead A.bits (some i.val) .neg)
    q.value 0 p.value true (p.reads+q.reads)

theorem rowRead_value (A : Input B d m t) (i : Fin t) : (rowRead A i).value = rowOK A i := by
  unfold rowRead rowOK Input.len
  rw [disjointRead_value _ _ _ _ _ _ _ 2]
  simp only [lenRead_value,refRead_value,Option.map_some]
  rfl

def queryCap (B M : ℕ) := Fetch.accesses B * (2*M)

theorem rowRead_bound (A : Input B d m t) (h : BoundedPort A.bits) (i : Fin t) :
    (rowRead A i).reads ≤ queryCap B A.bits.length := by
  let p := lenRead A.bits (some i.val) .pos
  let q := lenRead A.bits (some i.val) .neg
  let C := 2*A.bits.length
  have hp : p.value ≤ B := (lenRead_value ..).trans_le (A.lengths i .pos)
  have hq : q.value ≤ B := (lenRead_value ..).trans_le (A.lengths i .neg)
  have hp' := lenRead_bound h (some i.val) .pos
  have hq' := lenRead_bound h (some i.val) .neg
  apply (disjointRead_bound _ _ q.value 0 p.value true (p.reads+q.reads) C
    (refRead_bound h _ _) (refRead_bound h _ _)).trans
  have hmul := Nat.mul_le_mul hp (Nat.mul_le_mul_right C (Nat.succ_le_succ hq))
  have hsum : p.reads+q.reads ≤ C+C := Nat.add_le_add hp' hq'
  calc
    _ ≤ C+C+B*((B+1)*C) := Nat.add_le_add hsum hmul
    _ ≤ queryCap B A.bits.length := by
      change C+C+B*((B+1)*C) ≤ (2+2*B*(B+1))*C
      have hb : B*((B+1)*C) ≤ 2*(B*((B+1)*C)) := Nat.le_mul_of_pos_left _ (by decide)
      nlinarith only [hb]

def sideCount (A : Input B d m t) (u : Link m t) (s : Side) : Meter ℕ :=
  let z := (origin u s).map Fin.val
  let len := lenRead A.bits z s
  countRead (refRead A.bits z s) 0 0 len.value len.reads

theorem sideCount_value (A : Input B d m t) (u : Link m t) (s : Side) :
    (sideCount A u s).value = size A u s := by
  unfold sideCount size Input.len
  rw [countRead_value _ _ _ _ _ 1]
  simp only [refRead_value,lenRead_value]

theorem sideCount_bound (A : Input B d m t) (h : BoundedPort A.bits) (u : Link m t) (s : Side) :
    (sideCount A u s).reads ≤ (1+B*B)*(2*A.bits.length) := by
  let z := origin u s
  let p := lenRead A.bits (z.map Fin.val) s
  let C := 2*A.bits.length
  have hp : p.value ≤ B := (lenRead_value ..).trans_le (A.bound z s)
  have hp' := lenRead_bound h (z.map Fin.val) s
  apply (countRead_bound _ 0 0 p.value p.reads C (refRead_bound h _ _)).trans
  change p.reads+p.value*p.value*C ≤ (1+B*B)*C
  rw [Nat.add_mul,one_mul]
  exact Nat.add_le_add hp' (Nat.mul_le_mul_right C (Nat.mul_le_mul hp hp))

def narrowRead (A : Input B d m t) (u : Link m t) : Signed.Case → Meter Bool
  | .two =>
    let p := sideCount A u .pos
    let q := sideCount A u .neg
    ⟨decide (p.value+q.value ≤ 2),p.reads+q.reads⟩
  | .horn .horn => let q := sideCount A u .neg; ⟨decide (q.value ≤ 1),q.reads⟩
  | .horn .dualHorn => let p := sideCount A u .pos; ⟨decide (p.value ≤ 1),p.reads⟩
  | .general => ⟨true,0⟩

theorem narrowRead_value (A : Input B d m t) (u : Link m t) (k : Signed.Case) :
    (narrowRead A u k).value = narrow A u k := by
  cases k with
  | horn z => cases z <;> simp only [narrowRead,narrow,sideCount_value]
  | _ => simp only [narrowRead,narrow,sideCount_value]

theorem narrowRead_bound (A : Input B d m t) (h : BoundedPort A.bits) (u : Link m t) (k : Signed.Case) :
    (narrowRead A u k).reads ≤ queryCap B A.bits.length := by
  let C := 2*A.bits.length
  have hp := sideCount_bound A h u .pos
  have hq := sideCount_bound A h u .neg
  have hd : (1+B*B)*C + (1+B*B)*C ≤ queryCap B A.bits.length := by
    change (1+B*B)*C+(1+B*B)*C ≤ (2+2*B*(B+1))*C
    rw [← Nat.add_mul]
    exact Nat.mul_le_mul_right C (by nlinarith)
  cases k with
  | general => exact Nat.zero_le _
  | two => exact (Nat.add_le_add hp hq).trans hd
  | horn kind =>
    have he : (1+B*B)*C ≤ queryCap B A.bits.length := (Nat.le_add_right ..).trans hd
    cases kind
    · exact hq.trans he
    · exact hp.trans he

end Grid.Physical.Static.Run
