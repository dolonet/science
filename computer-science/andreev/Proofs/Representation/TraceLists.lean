import ComparisonRows

namespace Andreev.Comparison

open Polynomial Multiplicative Andreev.Digits Andreev.PowerTest

variable {K E T : Type*} [Field K] [Fintype K] [Field E] [Fintype T]

/-- Passing traces yield fixed row lists with a decoder given by the local witnesses. -/
theorem readable_of_trace (ι : K →+* E) (x : T → K) (U : Finset K)
    (e : T) (b : ZMod 3) (V : Submodule (ZMod 3) (T → ZMod 3)) (D : ℕ)
    (hrows : ∀ t, x t ∈ U) (h : HasReadout ι x e V b U D) :
    Readable x U D V e b := by
  classical
  obtain ⟨χ, g, W, _, rfl, _, _, _, F, hF⟩ := h
  let admits (y z : K) (u : Eˣ) : Prop :=
    SameAction (Fintype.card K) g u ∧
      ι z = ι (W.eval y) * ((u : E) + ↑(u⁻¹ : Eˣ))
  let S (y : K) : Set K := {z | (∃ u, admits y z u) ∧
    (y = x e → ι z = (g : E) + ↑(g⁻¹ : Eˣ))}
  let read (t : T) (z : K) : Bool :=
    decide (∃ u, admits (x t) z u ∧ toAdd (χ u) ≠ 0)
  have hpass (Z : K[X]) : Pass ι W (x e) g U D Z ↔ Old U S D Z := by
    constructor
    · rintro ⟨hdeg, hpin, hloc⟩
      exact ⟨hdeg, fun y hy => ⟨hloc y hy, fun hye => hye.symm ▸ hpin⟩⟩
    · rintro ⟨hdeg, hloc⟩
      exact ⟨hdeg, (hloc (x e) (hrows e)).2 rfl, fun y hy => (hloc y hy).1⟩
  let changeLists : {Z : K[X] // Pass ι W (x e) g U D Z} ≃
      {Z : K[X] // Old U S D Z} :=
    Equiv.subtypeEquivRight hpass
  refine ⟨S, read, F.trans changeLists, ?_⟩
  intro δ t
  change read t ((F δ).val.eval (x t)) = outcome (δ.val t)
  have hread :
      (∃ u, admits (x t) ((F δ).val.eval (x t)) u ∧ toAdd (χ u) ≠ 0) ↔
        δ.val t ≠ 0 := by
    constructor
    · rintro ⟨u, hu, hne⟩ hz
      exact hne ((hF δ t u hu.2).mp hz)
    · intro hne
      obtain ⟨u, hu⟩ := (F δ).property.2.2 (x t) (hrows t)
      exact ⟨u, hu, fun hz => hne ((hF δ t u hu.2).mpr hz)⟩
  simp only [read, outcome, hread]

#print axioms readable_of_trace

end Andreev.Comparison
