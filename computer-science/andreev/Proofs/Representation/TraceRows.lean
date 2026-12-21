import TimedTrace
import UnitSearch

namespace Andreev.Bit

open Polynomial Andreev.Comparison Andreev.Digits Andreev.PowerTest Multiplicative

variable {K E T : Type} [Field K] [Field E] [Fintype K]
  {ι : K →+* E} {y : T → K} {e : T} {V : Submodule (ZMod 3) (T → ZMod 3)}
  {b : ZMod 3} {U : Finset K} {D : ℕ}

namespace TraceData

variable (a : TraceData ι y e V b U D)

def allows (r s : K) (u : Eˣ) : Prop :=
  SameAction (Fintype.card K) a.g u ∧
    ι s = ι (a.W.eval r) * ((u : E) + ↑(u⁻¹ : Eˣ))

def row (r : K) : Set K := {s | (∃ u, a.allows r s u) ∧
  (r = y e → ι s = (a.g : E) + ↑(a.g⁻¹ : Eˣ))}

noncomputable def read (t : T) (s : K) : Bool :=
  truthBit (∃ u, a.allows (y t) s u ∧ toAdd (a.χ u) ≠ 0)

theorem rows (keep : ∀ t, y t ∈ U) :
    ∃ R : Pinned V e b ≃ {Z : K[X] // Old U a.row D Z},
      (∀ δ t, a.read t ((R δ).val.eval (y t)) = outcome (δ.val t)) ∧
      ∀ δ, (R δ).val = (a.F δ).val := by
  have pass (Z : K[X]) : Pass ι a.W (y e) a.g U D Z ↔ Old U a.row D Z := by
    constructor
    · rintro ⟨hdeg, hpin, hloc⟩
      exact ⟨hdeg, fun r hr => ⟨hloc r hr, fun he => he.symm ▸ hpin⟩⟩
    · rintro ⟨hdeg, hloc⟩
      exact ⟨hdeg, (hloc (y e) (keep e)).2 rfl, fun r hr => (hloc r hr).1⟩
  refine ⟨a.F.trans (Equiv.subtypeEquivRight pass), ?_, fun _ => rfl⟩
  intro δ t
  change a.read t ((a.F δ).val.eval (y t)) = outcome (δ.val t)
  apply Bool.eq_iff_iff.mpr
  rw [read, truthBit_iff, outcome, decide_eq_true_eq]
  constructor
  · rintro ⟨u, hu, hne⟩ hz
    exact hne ((a.reads δ t u hu.2).mp hz)
  · intro hne
    obtain ⟨u, hu⟩ := (a.F δ).property.2.2 (y t) (keep t)
    exact ⟨u, hu, fun hz => hne ((a.reads δ t u hu.2).mpr hz)⟩

end TraceData

#print axioms TraceData.rows

end Andreev.Bit
