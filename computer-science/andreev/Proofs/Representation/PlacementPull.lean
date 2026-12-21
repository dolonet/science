import InputPlacement

namespace Andreev.Bit

open Andreev.Network Andreev.CubicFiber

variable {I J : Type*} {A B : Type} [Fintype A] {x : I → List A} {w : J → List B}
  {V E D K T Y : I → Type} [∀ i, Field (K i)] [∀ i, Fintype (K i)]
  {v : ∀ i, Numbering (V i)} {e : ∀ i, Numbering (E i)} {z : ∀ i, Numbering (K i)}
  {H : ∀ i, Graph (V i) (E i) (D i)} {k : I → ℕ}
  {t : ∀ i, Numbering (T i)} {y : ∀ i, Numbering (Y i)}

theorem SideTime.pull [∀ i, Fintype (Y i)] {u : ∀ i, T i → K i}
    {a : ∀ i, SideData (I := Y i) (u i)}
    (time : SideTime x z t y a) (s : J → I) (env : WordTime w (fun j => x (s j))) :
    SideTime w (fun j => z (s j)) (fun j => t (s j)) (fun j => y (s j))
      (fun j => a (s j)) :=
  ⟨time.size.pull s env,time.coeff.pull s env,time.reps.pull s env,time.proj.pull s env,
    env.trans (time.count.reindex s),env.trans (time.degree.reindex s)⟩

theorem PlacementTime.pull {p : ∀ i, PlacedGraph (H i) (K i) (k i)}
    (time : PlacementTime x v e z p) (s : J → I) (env : WordTime w (fun j => x (s j))) :
    PlacementTime w (fun j => v (s j)) (fun j => e (s j)) (fun j => z (s j))
      (fun j => p (s j)) :=
  ⟨time.size.pull s env,time.addr.pull s env,time.left.pull s env,time.right.pull s env,
    time.place.pull s env,time.owner.pull s env⟩

#print axioms SideTime.pull
#print axioms PlacementTime.pull

end Andreev.Bit
