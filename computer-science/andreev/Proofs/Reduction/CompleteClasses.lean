import BuildInput

namespace Andreev.Bit

open Polynomial

/-- All input strings are in the domain of the deterministic reduction. -/
def DecisionComplete (L : List Bool → Prop) : Prop :=
  InNP L ∧ ∀ A, InNP A → ∃ f : List Bool → List Bool,
    WordTime id f ∧ ∀ x, A x ↔ L (f x)

def CountingComplete (F : List Bool → ℕ) : Prop :=
  InSharpP F ∧ ∀ G, InSharpP G → ∃ f : List Bool → List Bool,
    WordTime id f ∧ ∀ x, G x = F (f x)

/-- A separate equivalence for each instance, with no oracle supplied
to the machine computing the reducing map. -/
def WitnessReduction (V : BitRelation) : Prop :=
  ∀ (p : Polynomial ℕ) (R : BitRelation), FixedVerifier p R →
    ∃ f : List Bool → List Bool, WordTime id f ∧
      ∀ x, Nonempty ({b : Fin (p.eval x.length) → Bool // R x (List.ofFn b)} ≃
        {w // V (f x) w})

theorem WitnessReduction.decision {V : BitRelation} (h : WitnessReduction V)
    (member : InNP (fun y => ∃ w, V y w)) :
    DecisionComplete (fun y => ∃ w, V y w) := by
  refine ⟨member,?_⟩
  rintro A ⟨p,R,hr,ha⟩
  obtain ⟨f,time,exactly⟩ := h p R hr
  refine ⟨f,time,?_⟩
  intro x
  obtain ⟨e⟩ := exactly x
  rw [ha]
  constructor
  · rintro ⟨w,ok⟩
    have hw := hr.2 x w ok
    have word : ∀ n : ℕ, w.length = n → ∃ b : Fin n → Bool, List.ofFn b = w := by
      rintro n rfl
      exact ⟨w.get,List.ofFn_get _⟩
    obtain ⟨b,hb⟩ := word _ hw
    exact ⟨_,(e ⟨b,hb.symm ▸ ok⟩).property⟩
  · rintro ⟨w,ok⟩
    exact ⟨_,(e.symm ⟨w,ok⟩).property⟩

theorem WitnessReduction.counting {V : BitRelation} (h : WitnessReduction V)
    (member : InSharpP (fun y => Nat.card {w // V y w})) :
    CountingComplete (fun y => Nat.card {w // V y w}) := by
  refine ⟨member,?_⟩
  rintro G ⟨p,R,hr,hg⟩
  obtain ⟨f,time,exactly⟩ := h p R hr
  exact ⟨f,time,fun x => (hg x).trans (Nat.card_congr (exactly x).some)⟩

#print axioms DecisionComplete
#print axioms CountingComplete
#print axioms WitnessReduction
#print axioms WitnessReduction.decision
#print axioms WitnessReduction.counting

end Andreev.Bit
