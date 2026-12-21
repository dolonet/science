import OddBlockRead
import PointAddressTime
import MapPrime
import ChildOffsetTime
import ChildWeightTime

namespace Andreev.OddPack

open Andreev.Bit

def places (s d : ℕ) : Numbering (Place s d) := (Numbering.fin s).sum (siteNumber d)

def offsets : Numbering Offset :=
  (Numbering.fin 64).prod ((Numbering.fin 2).prod (Numbering.bool.prod (Numbering.fin 2)))

variable {I J : Type*} {A B : Type} {x : I → List A} {y : J → List B}
  {F : I → Type} [∀ i, Field (F i)] {f : ∀ i, Numbering (F i)}
  {s d p : I → ℕ} {g : ∀ i, Layout (F i) (p i) (s i) (d i)}

structure Clock (x : I → List A) (f : ∀ i, Numbering (F i))
    (g : ∀ i, Layout (F i) (p i) (s i) (d i)) : Prop where
  ops : FieldTime x f
  layout : LayoutTime x s d
  width : WordTime x (fun i => marks (g i).H)
  height : WordTime x (fun i => marks (g i).T)
  axis : ValueTime x f (fun i => (g i).θ)

theorem Clock.pull (h : Clock x f g) (r : J → I) (env : WordTime y (fun j => x (r j))) :
    Clock y (fun j => f (r j)) (fun j => g (r j)) :=
  ⟨h.ops.pull r env, h.layout.pull r env, env.trans (h.width.reindex r),
    env.trans (h.height.reindex r), h.axis.pull r env⟩

variable [Fintype A]

theorem Clock.siteSize (h : Clock x f g) : SizeTime x (fun i => places (s i) (d i)) :=
  (SizeTime.fin h.layout.bound).sum h.layout.siteSize

theorem offsets_size (x : I → List A) : SizeTime x (fun _ => offsets) :=
  WordTime.fixed x (marks offsets.size)

#print axioms Clock.pull
#print axioms Clock.siteSize
#print axioms offsets_size

end Andreev.OddPack
