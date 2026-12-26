import Grid.StaticRunLocate

/-! Entrypoints for the static interpreter. A consultation receives
its finite instruction and current name substitution before producing
the reader action. The other leaf actions use the same interface as
Dispatch. -/
namespace Grid.Physical.Static.Run
open Scan Direct Dispatch
variable {a b B d m t : ℕ}

abbrev Oracle (m t : ℕ) :=
  {a b : ℕ} → Sub a b m t → Direct.State a b → Scan.Family → ReaderStep Bool

def OracleAgrees (f : Action (Direct.Op m t)) (o : Oracle m t) : Prop :=
  ∀ {a b : ℕ} (u : Sub a b m t) (r : Direct.State a b) (f' : Family), o u r f' = f (.check (u.st r) f')

def defaultOracle (f : Action (Direct.Op m t)) : Oracle m t := fun u r fam => f (.check (u.st r) fam)

theorem defaultOracle_agrees (f : Action (Direct.Op m t)) : OracleAgrees f (defaultOracle f) :=
  fun _ _ _ => rfl

def returnWith (r : Stack B) (s : List Bool) (f : ReaderStep Bool) : Machine B :=
  let z := f s
  (.ret r z.1,z.2)

def enterScript (A : Input B d m t) (v : Fin m → Bool) (f : Action (Direct.Op m t))
    (o : Oracle m t) (u : Env a b m t) (r : Stack B) (s : List Bool) : Script a b → Machine B
  | .bit x => returnWith r s (f (.bit x))
  | .equal y z => returnWith r s (f (.equal (u.asSub.arg y) (u.asSub.arg z)))
  | .narrow z k => returnWith r s (f (.bit (narrow A (u.asSub.link z) k)))
  | .consult st fam => returnWith r s (o u.asSub st fam)
  | .peek i => returnWith r s (f (.bit (v (u.asSub.x i))))
  | .flip _ => (.enter (.neg::r),s)
  | .fork w _ _ => (.enter (.left w::r),s)
  | .cells g _ => (Fetch.loopStart g r m A.cells,s)
  | .rows g _ => (Fetch.loopStart g r t A.terms,s)
  | .refs i z _ =>
    let h := i.map u.asSub.y
    (Fetch.loopStart .all r (A.len h z) (A.bound h z),s)

theorem start_many (f : Action (Direct.Op m t)) (g : Fold) (r : Stack B) (s : List Bool)
    {n : ℕ} (h : n ≤ B) (p : Fin n → Direct.Code B m t) :
    (Fetch.loopStart g r n h,s) = Dispatch.enter f r s (.many g h p) := by
  cases n <;> rfl

theorem enterScript_exact (A : Input B d m t) (v : Fin m → Bool) (f : Action (Direct.Op m t))
    (o : Oracle m t) (h : OracleAgrees f o) (u : Env a b m t) (r : Stack B) (s : List Bool)
    (p : Script a b) : enterScript A v f o u r s p = Dispatch.enter f r s (expand A v u.asSub p) := by
  cases p with
  | consult st fam =>
    have he := h u.asSub st fam
    simp only [enterScript,he,returnWith,expand,Dispatch.enter]
  | cells g p => exact start_many ..
  | rows g p => exact start_many ..
  | refs i z p => exact start_many ..
  | _ => rfl

def enterFocus (A : Input B d m t) (v : Fin m → Bool) (f : Action (Direct.Op m t))
    (o : Oracle m t) (r : Stack B) (s : List Bool) (q : Focus m t) : Machine B :=
  enterScript A v f o q.env r s q.script

theorem enterFocus_exact (A : Input B d m t) (v : Fin m → Bool) (f : Action (Direct.Op m t))
    (o : Oracle m t) (h : OracleAgrees f o) (r : Stack B) (s : List Bool) (q : Focus m t) :
    enterFocus A v f o r s q = Dispatch.enter f r s (q.view A v) :=
  enterScript_exact A v f o h q.env r s q.script

def step (A : Input B d m t) (v : Fin m → Bool) (f : Action (Direct.Op m t))
    (o : Oracle m t) (q : Focus m t) : Machine B → Machine B
  | (.enter r,s) =>
    match locate A q r with
    | none => (.ret [] false,s)
    | some p => enterFocus A v f o r s p
  | (.ret r x,s) => (resume x r,s)

theorem step_exact (A : Input B d m t) (v : Fin m → Bool) (f : Action (Direct.Op m t))
    (o : Oracle m t) (h : OracleAgrees f o) (q : Focus m t) (s : Machine B) :
    step A v f o q s = Dispatch.step f (q.view A v) s := by
  rcases s with ⟨r|⟨r,x⟩,s⟩
  · simp only [step,Dispatch.step,← locate_exact A v q r]
    cases (locate A q r) with
    | none => rfl
    | some p => exact enterFocus_exact A v f o h r s p
  · rfl

def drive (A : Input B d m t) (v : Fin m → Bool) (f : Action (Direct.Op m t))
    (o : Oracle m t) (q : Focus m t) : ℕ → Machine B → Machine B
  | 0,s => s
  | k+1,s => drive A v f o q k (step A v f o q s)

theorem drive_exact (A : Input B d m t) (v : Fin m → Bool) (f : Action (Direct.Op m t))
    (o : Oracle m t) (h : OracleAgrees f o) (q : Focus m t) (k : ℕ) (s : Machine B) :
    drive A v f o q k s = Dispatch.drive f (q.view A v) k s := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih => simp only [drive,Dispatch.drive,ih,step_exact A v f o h]

theorem fromSub_exact (A : Input B d m t) (v : Fin m → Bool) (f : Action (Direct.Op m t))
    (o : Oracle m t) (h : OracleAgrees f o) (u : Sub a b m t) (p : Script a b) (k : ℕ) (s : Machine B) :
    drive A v f o (Focus.start (Env.ofSub u) p) k s = Dispatch.drive f (expand A v u p) k s := by
  rw [drive_exact A v f o h]
  simp only [Focus.view,Focus.start,Env.ofSub_view]

end Grid.Physical.Static.Run
