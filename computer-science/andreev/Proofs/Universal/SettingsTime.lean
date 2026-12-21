import GeometryTime
import TimedFactors
import CoordinateTime
import AddressClock

namespace Andreev.Bit

open Andreev.Two

variable {I U : Type*} {A B : Type} {x : I → List A} {y : U → List B}
  {F K X J : I → Type} [∀ i, Field (F i)] [∀ i, Field (K i)]
  [∀ i, Algebra (F i) (K i)] [∀ i, Fintype (F i)] [∀ i, Fintype (K i)]
  [∀ i, Fintype (X i)] {f : ∀ i, Numbering (F i)} {k : ∀ i, Numbering (K i)}
  {j : ∀ i, Numbering (J i)} {q : ∀ i, SquareField (F i) (K i)}
  {s : ∀ i, Settings (q i) (X i) (J i)}

structure SettingsTime (x : I → List A) (j : ∀ i, Numbering (J i))
    (f : ∀ i, Numbering (F i)) (k : ∀ i, Numbering (K i))
    (s : ∀ i, Settings (q i) (X i) (J i)) : Prop where
  beta : ValueTime x k (fun i => (s i).β)
  dir : MapTime x (fun i => pairNumber (X i) (j i)) k (fun i => (s i).d)
  weight : MapTime x (fun i => pairNumber (X i) (j i)) f (fun i => (s i).weight)
  rational : MapTime x (fun i => batchNumber (X i)) f (fun i => (s i).rational)

theorem SettingsTime.pull [Fintype A] (h : SettingsTime x j f k s)
    (a : U → I) (env : WordTime y (fun u => x (a u))) :
    SettingsTime y (fun u => j (a u)) (fun u => f (a u)) (fun u => k (a u))
      (fun u => s (a u)) :=
  ⟨h.beta.pull a env,h.dir.pull a env,h.weight.pull a env,h.rational.pull a env⟩

#print axioms SettingsTime
#print axioms SettingsTime.pull

end Andreev.Bit
