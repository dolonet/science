import ChooseFrame
import ArrayRule
import AllRules
import RoutePredicate

namespace Andreev.Bit

open DG29.TraceControls

def pointNumber (s d : ℕ) : Numbering (PackPoint s d) :=
  (Numbering.fin s).sum ((siteNumber d).sum (Numbering.fin s))

def panelCoordNumber (d : ℕ) := (siteNumber d).prod (panelNumber d)

variable {I J : Type*} {A B : Type} {x : I → List A} {w : J → List B}
  {F : I → Type} [∀ i, Field (F i)] [∀ i, Algebra Bit (F i)] {f : ∀ i, Numbering (F i)}
  {m s d : I → ℕ} {e : ∀ i, BitFrame (F i) (m i)} {num : Numbering Bit}

structure FrameTime (x : I → List A) (f : ∀ i, Numbering (F i)) (num : Numbering Bit)
    (e : ∀ i, BitFrame (F i) (m i)) : Prop where
  ops : FieldTime x f
  width : WordTime x (fun i => marks (m i))
  alpha : ValueTime x f (fun i => (e i).alpha)
  bits : MatrixTime x f (fun i => Numbering.fin (m i)) (fun _ => num)
    (fun i v j => (e i).coord v j)

variable [Fintype A]

theorem FrameTime.pull (t : FrameTime x f num e) (g : J → I)
    (env : WordTime w (fun j => x (g j))) :
    FrameTime w (fun j => f (g j)) num (fun j => e (g j)) :=
  ⟨t.ops.pull g env, env.trans (t.width.reindex g), t.alpha.pull g env, t.bits.pull g env⟩

theorem LayoutTime.pointSize (t : LayoutTime x s d) :
    SizeTime x (fun i => pointNumber (s i) (d i)) :=
  (SizeTime.fin t.bound).sum (t.siteSize.sum (SizeTime.fin t.bound))

theorem LayoutTime.panelCoordSize (t : LayoutTime x s d) :
    SizeTime x (fun i => panelCoordNumber (d i)) := t.siteSize.prod t.panelSize

theorem FieldTime.frame [∀ i, Fintype (F i)] (field : FieldTime x f)
    (card : ∀ i, Fintype.card (F i) = 2 ^ m i)
    (ms : WordTime x (fun i => marks (m i))) (num : Numbering Bit) :
    ∃ e : ∀ i, BitFrame (F i) (m i), FrameTime x f num e := by
  obtain ⟨e,alpha,bits⟩ := field.chooseFrame card ms num
  exact ⟨e,field,ms,alpha,bits⟩

#print axioms FrameTime.pull
#print axioms LayoutTime.pointSize
#print axioms LayoutTime.panelCoordSize
#print axioms FieldTime.frame

end Andreev.Bit
