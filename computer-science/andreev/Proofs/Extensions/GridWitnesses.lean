import GridFixed
import SearchNumber
import FieldArithmetic
import TruthTime

namespace Andreev.Bit

open DG285.Plane

/-- Select timed representatives of the quadratic direction and its complement. -/
theorem FieldTime.gridWitnesses {I : Type*} {A : Type} [Fintype A] {x : I → List A}
    {F K : I → Type} [∀ i, Field (F i)] [∀ i, Fintype (F i)] [∀ i, Field (K i)]
    {z : ∀ i, Numbering (K i)} (h : FieldTime x z) (t : ∀ i, Tower (F i) (K i))
    (base : WordTime x (fun i => marks (Fintype.card (F i)))) :
    ∃ v : ∀ i, Tower (F i) (K i), ValueTime x z (fun i => (v i).ω) ∧
      ValueTime x z (fun i => (v i).γ) := by
  let omegaOK (i : I) (a : K i) := (t i).σ a ≠ a ∧ (t i).σ ((t i).σ a) = a
  let gammaOK (i : I) (a : K i) := (t i).σ ((t i).σ a) ≠ a
  have omegaTest : TestTime x z omegaOK := by
    refine TestTime.build _ h.size ?_
    intro J B _ y s a env ha
    have field := h.pull s env
    have order := env.trans (base.reindex s)
    have one := field.pow ha order
    have two := field.pow one order
    simpa only [omegaOK, (t _).pow] using (one.eq ha).truthNot.truthAnd (two.eq ha)
  have gammaTest : TestTime x z gammaOK := by
    refine TestTime.build _ h.size ?_
    intro J B _ y s a env ha
    have field := h.pull s env
    have order := env.trans (base.reindex s)
    have two := field.pow (field.pow ha order) order
    simpa only [gammaOK, (t _).pow] using (two.eq ha).truthNot
  have omegaExists (i : I) : ∃ a, omegaOK i a :=
    ⟨(t i).ω, (t i).moving, (t i).square⟩
  have gammaExists (i : I) : ∃ a, gammaOK i a :=
    ⟨(t i).γ, (t i).outside⟩
  let v (i : I) : Tower (F i) (K i) :=
    { t i with
      ω := (z i).first (omegaOK i) (omegaExists i)
      moving := ((z i).first_spec (omegaOK i) (omegaExists i)).1
      square := ((z i).first_spec (omegaOK i) (omegaExists i)).2
      γ := (z i).first (gammaOK i) (gammaExists i)
      outside := (z i).first_spec (gammaOK i) (gammaExists i) }
  exact ⟨v, omegaTest.first h.size omegaExists, gammaTest.first h.size gammaExists⟩

#print axioms Andreev.Bit.FieldTime.gridWitnesses

end Andreev.Bit
