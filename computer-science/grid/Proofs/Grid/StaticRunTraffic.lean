import Grid.StaticRunMeter

/-! Measured directory movements for a complete controller step.
Equality and consultation still call the supplied leaf actions, and
an assignment lookup still uses the supplied vector port. Their
execution and movements have separate contracts. -/
namespace Grid.Physical.Static.Run
open Scan Direct Dispatch Succinct SuccinctCost
variable {a b d B m t : ℕ}

def enterRead (A : Input B d m t) (v : Fin m → Bool) (f : Action (Direct.Op m t))
    (o : Oracle m t) (u : Env a b m t) (r : Stack B) (s : List Bool) (p : Script a b) : Meter (Machine B) :=
  match p with
  | .refs i z _ =>
    let h := i.map u.asSub.y
    let len := lenRead A.bits (h.map Fin.val) z
    let hb : len.value ≤ B := (lenRead_value ..).trans_le (A.bound h z)
    ⟨(Fetch.loopStart .all r len.value hb,s),len.reads⟩
  | .narrow z k =>
    let width := narrowRead A (u.asSub.link z) k
    ⟨returnWith r s (f (.bit width.value)),width.reads⟩
  | _ => ⟨enterScript A v f o u r s p,0⟩

theorem enterRead_value (A : Input B d m t) (v : Fin m → Bool) (f : Action (Direct.Op m t))
    (o : Oracle m t) (u : Env a b m t) (r : Stack B) (s : List Bool) (p : Script a b) :
    (enterRead A v f o u r s p).value = enterScript A v f o u r s p := by
  cases p <;> try rfl
  · simp only [enterRead,enterScript,narrowRead_value]
  · simp only [enterRead,enterScript,lenRead_value,Input.len]

theorem enterRead_bound (A : Input B d m t) (h : BoundedPort A.bits) (v : Fin m → Bool)
    (f : Action (Direct.Op m t)) (o : Oracle m t) (u : Env a b m t)
    (r : Stack B) (s : List Bool) (p : Script a b) :
    (enterRead A v f o u r s p).reads ≤ queryCap B A.bits.length := by
  cases p <;> try exact Nat.zero_le _
  · exact narrowRead_bound A h _ _
  · exact (lenRead_bound h _ _).trans (Nat.le_mul_of_pos_left _
      (Nat.lt_of_lt_of_le (by decide : 0 < 2) (Nat.le_add_right ..)))

def stepRead (A : Input B d m t) (v : Fin m → Bool) (f : Action (Direct.Op m t))
    (o : Oracle m t) (q : Focus m t) : Machine B → Meter (Machine B)
  | (.ret r x,s) => ⟨(resume x r,s),0⟩
  | (.enter r,s) =>
    let a := locateRead A q r
    match a.value with
    | none => ⟨(.ret [] false,s),a.reads⟩
    | some p =>
      let b := enterRead A v f o p.env r s p.script
      ⟨b.value,a.reads+b.reads⟩

theorem stepRead_value (A : Input B d m t) (v : Fin m → Bool) (f : Action (Direct.Op m t))
    (o : Oracle m t) (q : Focus m t) (s : Machine B) :
    (stepRead A v f o q s).value = Run.step A v f o q s := by
  rcases s with ⟨r|⟨_,_⟩,s⟩
  · simp only [stepRead,Run.step,locateRead_value]
    cases locate A q r with
    | none => rfl
    | some p => exact enterRead_value A v f o p.env r s p.script
  · rfl

theorem stepRead_bound (A : Input B d m t) (h : BoundedPort A.bits) (v : Fin m → Bool)
    (f : Action (Direct.Op m t)) (o : Oracle m t) (q : Focus m t) (s : Machine B) :
    (stepRead A v f o q s).reads ≤ (depth s.1+1)*queryCap B A.bits.length := by
  rcases s with ⟨r|⟨_,_⟩,s⟩
  · have hl := locateRead_bound A h q r
    simp only [stepRead,depth,Nat.succ_mul r.length (queryCap B A.bits.length)]
    cases (locateRead A q r).value with
    | none => exact hl.trans (Nat.le_add_right ..)
    | some p => exact Nat.add_le_add hl (enterRead_bound A h v f o p.env r s p.script)
  · exact Nat.zero_le _

def driveRead (A : Input B d m t) (v : Fin m → Bool) (f : Action (Direct.Op m t))
    (o : Oracle m t) (q : Focus m t) : ℕ → Machine B → ℕ → Meter (Machine B)
  | 0,s,n => ⟨s,n⟩
  | k+1,s,n =>
    let z := stepRead A v f o q s
    driveRead A v f o q k z.value (n+z.reads)

theorem driveRead_value (A : Input B d m t) (v : Fin m → Bool) (f : Action (Direct.Op m t))
    (o : Oracle m t) (q : Focus m t) (k : ℕ) (s : Machine B) (n : ℕ) :
    (driveRead A v f o q k s n).value = Run.drive A v f o q k s := by
  induction k generalizing s n with
  | zero => rfl
  | succ k ih => simp only [driveRead,Run.drive,ih,stepRead_value]

theorem driveRead_bound (A : Input B d m t) (h : BoundedPort A.bits) (v : Fin m → Bool)
    (f : Action (Direct.Op m t)) (o : Oracle m t) (q : Focus m t) (k : ℕ) (s : Machine B) (n g : ℕ)
    (hg : ∀ i, depth (Run.drive A v f o q i s).1 ≤ g) :
    (driveRead A v f o q k s n).reads ≤ n+k*((g+1)*queryCap B A.bits.length) := by
  induction k generalizing s n with
  | zero => simp [driveRead]
  | succ k ih =>
    have he : (stepRead A v f o q s).reads ≤ (g+1)*queryCap B A.bits.length :=
      (stepRead_bound A h v f o q s).trans
        (Nat.mul_le_mul_right _ (Nat.add_le_add_right (hg 0) 1))
    have hg' (i : ℕ) : depth (Run.drive A v f o q i (stepRead A v f o q s).value).1 ≤ g := by
      rw [stepRead_value]
      exact hg (i+1)
    rw [driveRead,Nat.succ_mul k ((g+1)*queryCap B A.bits.length)]
    exact (ih _ _ hg').trans (by omega)

theorem controller_traffic (A : Input B d m t) (h : BoundedPort A.bits) (v : Fin m → Bool)
    (f : Action (Direct.Op m t)) (o : Oracle m t) (ho : OracleAgrees f o) (q : Focus m t)
    (k : ℕ) (s : List Bool) :
    (driveRead A v f o q k (.enter [],s) 0).reads ≤ k*((height q.script+1)*queryCap B A.bits.length) :=
  (driveRead_bound A h v f o q k (.enter [],s) 0 (height q.script)
    (fun i => drive_bound A v f o ho q i s)).trans_eq (Nat.zero_add _)

end Grid.Physical.Static.Run
