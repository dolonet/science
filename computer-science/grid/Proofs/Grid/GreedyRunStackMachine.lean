import Grid.GreedyRunStackLayout
import Grid.GreedyRunBlockMachine

/-! Scan an addressed track to its first empty entry and rewind to
the permanent front marker. A stack primitive does not allocate
an independently movable head. -/
namespace Grid.GreedyRun.Stacks
open ApproxRun Control
variable {S α : Type} {k : ℕ}

abbrev Phase (S : Type) := Option (Fin 4 × S)

def ready (q : S) : Phase S := some (0,q)
def seek (q : S) : Phase S := some (1,q)
def take (q : S) : Phase S := some (2,q)
def rewind (q : S) : Phase S := some (3,q)

def interface (X : Op S α k) : Option (Fin k) :=
  match X with | .act .. => none | .push j .. | .pop j .. => some j

def beginOp (q : S) (w : Cell α k) : Op S α k → Command (Phase S) (Cell α k)
  | .act r m e => ⟨ready r,m,w,.stay,e⟩
  | _ => ⟨seek q,.stay,w,.right,none⟩

def finishSeek (q : S) (w : Cell α k) : Op S α k → Command (Phase S) (Cell α k)
  | .push j x r => ⟨rewind r,.stay,edit w j (some x),.left,none⟩
  | .pop _ _ => ⟨take q,.stay,w,.left,none⟩
  | .act .. => ⟨ready q,.stay,w,.stay,none⟩

def findTip (q : S) (w : Cell α k) (p : Op S α k) : Command (Phase S) (Cell α k) :=
  match interface p with
  | none => ⟨ready q,.stay,w,.stay,none⟩
  | some i => if (slot w i).isSome then ⟨seek q,.stay,w,.right,none⟩ else finishSeek q w p

def finishPop (q : S) (w : Cell α k) : Op S α k → Command (Phase S) (Cell α k)
  | .pop j r =>
    if isAnchor w then ⟨ready (r none),.stay,w,.stay,none⟩
    else ⟨rewind (r (slot w j)),.stay,edit w j none,.left,none⟩
  | _ => ⟨ready q,.stay,w,.stay,none⟩

def command (M : Machine S α k) : Phase S → Mark → Cell α k → Command (Phase S) (Cell α k)
  | none,_,_ => ⟨ready M.start,.stay,anchor,.stay,none⟩
  | some (t,q),i,w => match t.val with
    | 0 => beginOp q w (M.command q i)
    | 1 => findTip q w (M.command q i)
    | 2 => finishPop q w (M.command q i)
    | _ => if isAnchor w then ⟨ready q,.stay,w,.stay,none⟩ else ⟨rewind q,.stay,w,.left,none⟩

def stop (M : Machine S α k) : Phase S → Bool
  | none => false
  | some (t,q) => (t.val == 0) && M.halt q

def tapeMachine (M : Machine S α k) : Control.Machine (Phase S) (Cell α k) :=
  ⟨none,vacant,stop M,command M⟩

abbrev TapeConfig (S α : Type) (k : ℕ) := Config (Phase S) (Cell α k)

def base (s : State S α k) (t : Tape (Cell α k)) : TapeConfig S α k :=
  ⟨ready s.control,s.input,t,s.out⟩

def physical (s : State S α k) (t : Tape (Cell α k)) :=
  ∃ f, Packed s.stack f ∧ Stored vacant f 0 t

private theorem keep (w : Tape (Cell α k)) : {w with cell := w.cell} = w := by cases w; rfl

private theorem not_anchor {w : Cell α k} (h : w ≠ anchor) : isAnchor w = false := by
  cases e : isAnchor w with
  | false => rfl
  | true => exact False.elim (h ((isAnchor_true _).mp e))

theorem rewind_to_base (M : Machine S α k) (q : S) (h : Head) (out : List Bool)
    {f : ℤ → Cell α k} {mem : Fin k → List α} (P : Packed mem f)
    (n : ℕ) (t : Tape (Cell α k)) (T : Stored vacant f n t) :
    ∃ t', Steps (tapeMachine M) (n+1) ⟨rewind q,h,t,out⟩ ⟨ready q,h,t',out⟩ ∧ Stored vacant f 0 t' := by
  induction n generalizing t with
  | zero =>
    have hb : isAnchor t.cell = true := (isAnchor_true _).mpr (T.at_cell.trans P.1)
    have hstep : (tapeMachine M).step ⟨rewind q,h,t,out⟩ = ⟨ready q,h,t,out⟩ := by
      simp [tapeMachine,Control.Machine.step,command,rewind,hb,keep,Tape.move,Head.move,Config.push]
    refine ⟨t,?_ ,T⟩
    rw [← hstep]
    exact Steps.single rfl
  | succ n ih =>
    have hb : isAnchor t.cell = false := not_anchor (fun h => (P.2 n).1 (T.at_cell.symm.trans h))
    have hstep : (tapeMachine M).step ⟨rewind q,h,t,out⟩ = ⟨rewind q,h,t.move vacant .left,out⟩ := by
      simp [tapeMachine,Control.Machine.step,command,rewind,hb,keep,Head.move,Config.push]
    have hT : Stored vacant f (n:ℤ) (t.move vacant .left) := by simpa [Virtual.offset] using T.move .left
    obtain ⟨t',H,hT'⟩ := ih _ hT
    refine ⟨t',Steps.cons (s:=⟨rewind q,h,t,out⟩) rfl ?_,hT'⟩
    rwa [hstep]

theorem seek_tip (M : Machine S α k) (q : S) (h : Head) (out : List Bool)
    {f : ℤ → Cell α k} {mem : Fin k → List α} (P : Packed mem f)
    (i : Fin k) (I : interface (M.command q h.cell) = some i) (j dist : ℕ)
    (hd : j+dist = (mem i).length) (t : Tape (Cell α k)) (T : Stored vacant f ((j:ℤ)+1) t) :
    ∃ t', Steps (tapeMachine M) dist ⟨seek q,h,t,out⟩ ⟨seek q,h,t',out⟩ ∧
      Stored vacant f (((mem i).length:ℤ)+1) t' := by
  induction dist generalizing j t with
  | zero =>
    rw [Nat.add_zero] at hd
    exact ⟨t,.nil _,hd ▸ T⟩
  | succ d ih =>
    have hb : (slot t.cell i).isSome = true := by
      rw [T.at_cell]
      exact P.present i j (by omega)
    have hstep : (tapeMachine M).step ⟨seek q,h,t,out⟩ = ⟨seek q,h,t.move vacant .right,out⟩ := by
      simp [tapeMachine,Control.Machine.step,command,seek,findTip,I,hb,keep,Head.move,Config.push]
    have hT : Stored vacant f (((j+1:ℕ):ℤ)+1) (t.move vacant .right) := by
      simpa [Virtual.offset] using T.move .right
    obtain ⟨t',H,hT'⟩ := ih (j+1) (by omega) _ hT
    refine ⟨t',Steps.cons (s:=⟨seek q,h,t,out⟩) rfl ?_,hT'⟩
    rwa [hstep]

end Grid.GreedyRun.Stacks
