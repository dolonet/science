import TimedForms

namespace Andreev.Bit

open DG285.Membership.FieldInput

attribute [local instance] BuildInput.fieldFin

theorem BuildInput.fieldChar (i : BuildInput) : CharP (AdjoinRoot i.f) i.p :=
  charP_of_injective_algebraMap' (ZMod i.p) (AdjoinRoot i.f) i.p

attribute [local instance] BuildInput.fieldChar

theorem BuildInput.readPair {I : Type*} (s : I → BuildInput)
    (hh : ∀ i, 2 < (s i).f.natDegree) :
    ∃ η ℓ : ∀ i, AdjoinRoot (s i).f →ₗ[ZMod (s i).p] (Fin 2 → ZMod (s i).p),
      (∀ i, Function.Surjective (ℓ i)) ∧ (∀ i a, η i (a ^ (s i).p - a) = ℓ i a) ∧
      MapTime (fun i => (s i).word) (fun i => (s i).number)
        (fun i => (Numbering.ofEquiv (primeIndex (s i).p)).two) (fun i a => η i a) ∧
      MapTime (fun i => (s i).word) (fun i => (s i).number)
        (fun i => (Numbering.ofEquiv (primeIndex (s i).p)).two) (fun i a => ℓ i a) := by
  have env := WordTime.self (fun i => (s i).word)
  exact (field_time.pull s env).readForms (p := fun i => (s i).p)
    (prime_time.pull s env) (prime_time.size.reindex s) (degreeTime.reindex s)
    (fun i => (s i).coords) (coordinateTime.pull s env)
    (fun i => card_residue (s i).f (s i).monic) hh

#print axioms BuildInput.fieldChar
#print axioms BuildInput.readPair

end Andreev.Bit
