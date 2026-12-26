import Grid.DirectForce

/-! Running a local test requires only the bit stream and numeric
registers. The proof identifies the command at every stack position. -/
namespace Grid.Physical.Direct
open Finset Succinct SuccinctCost Scan
open ScanDigits (SignedRow signedSum)
open Dispatch (Tree)
variable {d B m t i j k : ℕ} {n : Fin d → ℤ}
variable {X : Finset (Point (Fin d))} {l : List (Raw (Fin d) B)}
variable {D : Tape X l} {F : Book D}
variable {E : Tape (screen n) l}

def active (A : Input B d m t) (r : State m t) (f : Family) (j : Fin m) :=
  live A r f (point j)

theorem active_code (P : Wire.Port F) (r : Wire.State X l) (f : Family) (j : Fin X.card) :
    active (feed P) (erase r) f j = coded (Wire.live P r f j) l :=
  live_code P r f ((cellArg j).raise (by decide))

def command (A : Input B d m t) (r : State m t) (f : Family) : Job m → Code B m t
  | .active j => active A r f j
  | .edge u v =>
    .fork true (active A r f (callCell u))
      (.fork true (active A r f (callCell v)) (choose A r f (edge u v)))
  | .empty => choose A r f (fun _ _ => .leaf (.bit false))
  | .propagate k v j =>
    .fork true (active A r f j)
      (join (.leaf (.bit (cell v j))) (force A r f (antecedent A r f v k) (exclude j k)))
  | .final k v => clean A r f (finalCheck A r f v k)
  | .image s =>
    let v := fun j : Fin m => (s.get? j.val).getD false
    clean A r f (fun u x => inv (!u) (color A r f v x))

theorem command_code (P : Wire.Port F) (r : Wire.State X l) (f : Family) (a : Fetch.Job X) :
    command (feed P) (erase r) f (question a) = coded (Fetch.formula P r f a) l := by
  cases a with
  | active j => exact active_code P r f j
  | edge u v =>
    simp only [question,command,active_code,choose_code P r f (edge_code (l:=l) (X:=X) u v)]
    rfl
  | empty =>
    change choose _ _ _ _ = coded (Wire.choose P r f emptyQuery) l
    apply choose_code
    intro s x; rfl
  | propagate k v j =>
    simp only [question,command,active_code,
      force_code P r f (antecedent_code P r f v k) (exclude_code (l:=l) (X:=X) j k)]
    rfl
  | final k v => exact clean_code P r f (final_code P r f v k)
  | image s =>
    simp only [question,command,Fetch.formula]
    apply clean_code
    intro u x; simp only [color_code,inv_code]

def operation (A : Input B d m t) (b : Engine) (solve : State m t → Family → Job m → Bool) :
    Dispatch.Action (Op m t)
  | .bit x => ReaderStep.bit x
  | .equal a c => ReaderStep.bit
      (((BookTape.compareBookInput (d:=d) A.bits a c).map ScanDigits.Comparison.equal).getD false)
  | .check r f => localCall (solve r f) b

def base (A : Input B d m t) := operation A .plain (fun _ _ _ => false)

theorem base_eq (P : Wire.Port F) (a : Dispatch.Op X l) :
    base (feed P) (token a) = Dispatch.operation P .plain a := by
  cases a <;> rfl

def solve (A : Input B d m t) (r : State m t) (f : Family) (a : Job m) :=
  Dispatch.output (Dispatch.drive (base A) (command A r f a)
    (Dispatch.steps A.bits.length 38) (.enter [],[])).1

theorem solve_eq (P : Wire.Port F) (r : Wire.State X l) (f : Family) (a : Fetch.Job X) :
    solve (feed P) (erase r) f (question a) = Fetch.getBit P r f a := by
  let p := Fetch.formula P r f a
  have hh : (Dispatch.lower l p).height ≤ 38 :=
    (Dispatch.lower_cost _).2.trans ((live_le _).trans (Fetch.grade_bound a))
  have hb : B ≤ P.bits.length := P.valid.symm ▸ BookTape.bookTape_bound F
  have hc := (Dispatch.weight_bound _ hh).trans (Nat.pow_le_pow_left (Nat.add_le_add_right hb 4) 38)
  obtain ⟨he,_⟩ := Dispatch.machine (Dispatch.operation P .plain) _ _ _ hh hc []
  rw [solve,command_code,coded,drive_map (base_eq P),(Fetch.perform_spec P r f a).1]
  change Dispatch.output (Dispatch.drive _ (Dispatch.lower l p) (2*(P.bits.length+4)^38) _).1 = _
  rw [he,Dispatch.lower_eval]; rfl

theorem operation_eq (P : Wire.Port F) (b : Engine) (a : Dispatch.Op X l) :
    operation (feed P) b (solve (feed P)) (token a) = Dispatch.operation P b a := by
  cases a with
  | check r f => exact localCall_eq P r f _ b (solve_eq P r f)
  | _ => rfl

end Grid.Physical.Direct
