import EvenTower
import GridPad
import GridReadable

namespace Andreev.Lines

open Andreev.Network DG285.Plane

/-- The bijection and the two distinct data symbols at the full
degree range of the line grid. -/
theorem grid_field {s n m k : ℕ} (hs : 2 ≤ s) (c : RawCircuit n m) (hm : m ≤ s)
    (K : Type) [Field K] [Fintype K] (P r : ℕ) (hp : IsPrimePow P) (hr : 2 ≤ r)
    (card : Fintype.card K = P^(2*r)) (big : 8*(s-1) < P)
    (low : P*(s-1) ≤ k) (gap : 2*s*P-s^2+1 ≤ Fintype.card K-k) :
    ∃ a : ReadableTable K k c.accepted, ∀ i b, (a.symbols i b).card = 1 := by
  obtain ⟨p,h,prime,pos,rfl⟩ := (isPrimePow_nat_iff P).mp hp
  letI : Fact p.Prime := ⟨prime⟩
  let d := gridPad c hs hm
  obtain ⟨w⟩ := even_grid p h r pos.ne' hr card d big low gap
  obtain ⟨a,one,_⟩ := grid_readable d w c.accepted (grid_pad_accepted c hs hm)
  exact ⟨a,one⟩

#print axioms grid_field

end Andreev.Lines
