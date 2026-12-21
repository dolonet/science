import SchemeLetters
import TimedGridRows

namespace Andreev.Bit

open DG285.Plane Andreev.Lines

variable {I J : Type*} {A B : Type} {x : I → List A} {y : J → List B}
  {F K : I → Type} [∀ i, Field (F i)] [∀ i, Fintype (F i)] [∀ i, Field (K i)]
  [∀ i, Fintype (K i)] {f : ∀ i, Numbering (F i)} {z : ∀ i, Numbering (K i)}
  {t : ∀ i, Tower (F i) (K i)} {s k : I → ℕ} {u : ∀ i, Scheme (F i) (s i)}
  {g : ∀ i, KeptGrid (t i) (u i) (k i)}

structure GridTime (x : I → List A) (f : ∀ i, Numbering (F i))
    (z : ∀ i, Numbering (K i)) (g : ∀ i, KeptGrid (t i) (u i) (k i)) : Prop where
  tower : TowerTime x f z t
  scheme : SchemeTime x f u
  cap : WordTime x (fun i => marks (k i))
  used : TestTime x z (fun i a => a ∈ (g i).U)
  zero : TestTime x z (fun i a => a ∈ (g i).Z)

theorem GridTime.pull [Fintype A] (h : GridTime x f z g)
    (r : J → I) (env : WordTime y (fun j => x (r j))) :
    GridTime y (fun j => f (r j)) (fun j => z (r j)) (fun j => g (r j)) :=
  ⟨h.tower.pull r env, h.scheme.pull r env, env.trans (h.cap.reindex r),
    h.used.pull r env, h.zero.pull r env⟩

#print axioms GridTime
#print axioms GridTime.pull

end Andreev.Bit
