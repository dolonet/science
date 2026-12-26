import Grid.StaticRunEnv

/-! Read the selected instruction and bind only the address needed to
follow its child. A dispatch visits one branch of the static program,
including at most one sign reference or row-validity query per descent. -/
namespace Grid.Physical.Static.Run
open Scan Direct Dispatch
variable {a b B d m t : ℕ}

structure Focus (m t : ℕ) where
  a : ℕ
  b : ℕ
  env : Env a b m t
  script : Script a b

def Focus.start (u : Env a b m t) (p : Script a b) : Focus m t := ⟨a,b,u,p⟩

def Focus.view (A : Input B d m t) (v : Fin m → Bool) (q : Focus m t) : Direct.Code B m t :=
  expand A v q.env.asSub q.script

def child (A : Input B d m t) (u : Env a b m t) :
    Script a b → Mark B → Option (Focus m t)
  | .flip p,.neg => some (Focus.start u p)
  | .fork _ p _,.left _ => some (Focus.start u p)
  | .fork _ _ q,.right .. => some (Focus.start u q)
  | .cells _ q,.tick _ _ k =>
    if h : k.val < m then some (Focus.start (u.bindX ⟨k.val,h⟩) q) else none
  | .rows f q,.tick _ _ k =>
    if h : k.val < t then
      let i : Fin t := ⟨k.val,h⟩
      if rowOK A i then some (Focus.start (u.bindY i) q)
      else some (Focus.start u (.bit (ReaderStep.every f)))
    else none
  | .refs z s q,.tick _ _ k =>
    let r := z.map u.asSub.y
    if h : k.val < A.len r s then some (Focus.start (u.bindX (A.addr r s ⟨k.val,h⟩)) q)
    else none
  | _,_ => none

def down (A : Input B d m t) (q : Focus m t) (k : Mark B) := child A q.env q.script k

theorem child_exact (A : Input B d m t) (v : Fin m → Bool) (u : Env a b m t)
    (p : Script a b) (k : Mark B) :
    (child A u p k).map (Focus.view A v) = Dispatch.down (expand A v u.asSub p) k := by
  cases p <;> cases k <;> try rfl
  · simp only [child,expand,Dispatch.down]
    split <;> simp [Focus.view,Focus.start]
  · simp only [child,expand,Direct.raw,Dispatch.down]
    split
    · split <;> simp [Focus.view,Focus.start,expand, *]
    · rfl
  · simp only [child,expand,Dispatch.down]
    split <;> simp [Focus.view,Focus.start]

theorem down_exact (A : Input B d m t) (v : Fin m → Bool) (q : Focus m t) (k : Mark B) :
    (down A q k).map (Focus.view A v) = Dispatch.down (q.view A v) k :=
  child_exact A v q.env q.script k

def replay (A : Input B d m t) (q : Option (Focus m t)) (path : List (Mark B)) :=
  path.foldl (fun u k => u.bind (fun p => down A p k)) q

def locate (A : Input B d m t) (q : Focus m t) (r : Stack B) := replay A (some q) r.reverse

@[simp] theorem locate_nil (A : Input B d m t) (q : Focus m t) : locate A q [] = some q := rfl

@[simp] theorem locate_cons (A : Input B d m t) (q : Focus m t) (k : Mark B) (r : Stack B) :
    locate A q (k::r) = (locate A q r).bind (fun p => down A p k) := by
  simp only [locate,replay,List.reverse_cons,List.foldl_append,List.foldl_cons,List.foldl_nil]

theorem locate_exact (A : Input B d m t) (v : Fin m → Bool) (q : Focus m t) (r : Stack B) :
    (locate A q r).map (Focus.view A v) = Dispatch.locate (q.view A v) r := by
  induction r with
  | nil => rfl
  | cons k r ih =>
    rw [locate_cons,Dispatch.locate,← ih]
    cases (locate A q r) with
    | none => rfl
    | some p => exact down_exact A v p k

end Grid.Physical.Static.Run
