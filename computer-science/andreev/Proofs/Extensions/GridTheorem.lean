import GridCost
import GridPrepareInput
import GridField

namespace Andreev.Bit

open Andreev.Network Andreev.Lines DG285.Plane

attribute [local instance] GridInput.fieldFin

/-- The subfield grid on the entire degree interval, with the same
singleton lists for the construction and both directions of the bijection. -/
theorem grid_theorem :
    (∀ {s n m k : ℕ}, 2 ≤ s → ∀ c : RawCircuit n m, m ≤ s →
      ∀ (K : Type) [Field K] [Fintype K] (P r : ℕ), IsPrimePow P → 2 ≤ r →
        Fintype.card K = P^(2*r) → 8*(s-1) < P → P*(s-1) ≤ k →
        2*s*P-s^2+1 ≤ Fintype.card K-k →
        ∃ a : ReadableTable K k c.accepted, ∀ i b, (a.symbols i b).card = 1) ∧
    ∃ w : ∀ i : GridInput, i.Table, GridInput.Cost w ∧
      ∀ i j b, ((w i).symbols j b).card = 1 := by
  classical
  refine ⟨fun hs c hm K _ _ => grid_field hs c hm K, ?_⟩
  obtain ⟨F,field,fin,f,t,u,g,time,card⟩ := GridInput.prepare
  letI : ∀ i, Field (F i) := field
  letI : ∀ i, Fintype (F i) := fin
  choose w hw using fun i : GridInput =>
    (g i).spec i.padded (by rw [card]; exact i.big) i.c.accepted (grid_pad_accepted i.c i.hs i.hm)
  refine ⟨w, GridInput.cost time card hw, ?_⟩
  intro i j b
  have eq : (w i).symbols j b = {gridSymbol (g i) i.padded j b} := by
    ext y
    rw [Finset.mem_singleton]
    exact (hw i).label j b y
  rw [eq, Finset.card_singleton]

#print axioms grid_theorem

end Andreev.Bit
