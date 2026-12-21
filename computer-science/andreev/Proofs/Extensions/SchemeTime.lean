import TowerTime
import GridRetain

namespace Andreev.Bit

open DG285.Plane

variable {I J : Type*} {A B : Type} {x : I → List A} {y : J → List B}
  {F : I → Type} {f : ∀ i, Numbering (F i)} {s : I → ℕ} {u : ∀ i, Scheme (F i) (s i)}

structure SchemeTime (x : I → List A) (f : ∀ i, Numbering (F i))
    (u : ∀ i, Scheme (F i) (s i)) : Prop where
  size : WordTime x (fun i => marks (s i))
  left : MapTime x (fun i => Numbering.fin (s i)) f (fun i j => (u i).A j)
  right : MapTime x (fun i => Numbering.fin (s i)) f (fun i j => (u i).B j)
  bit : ∀ b, ValueTime x f (fun i => (u i).bit b)
  record : ∀ r, ValueTime x f (fun i => (u i).enc r)

theorem SchemeTime.pull [Fintype A] (h : SchemeTime x f u)
    (r : J → I) (env : WordTime y (fun j => x (r j))) :
    SchemeTime y (fun j => f (r j)) (fun j => u (r j)) :=
  ⟨env.trans (h.size.reindex r), h.left.pull r env, h.right.pull r env,
    fun b => (h.bit b).pull r env, fun a => (h.record a).pull r env⟩

#print axioms SchemeTime
#print axioms SchemeTime.pull

end Andreev.Bit
