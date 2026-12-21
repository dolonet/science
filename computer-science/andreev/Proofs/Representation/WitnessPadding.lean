import WitnessClasses

namespace Andreev.Bit

open Polynomial

variable {R : BitRelation} {p : Polynomial ℕ}

theorem VerifierTime.pad (time : VerifierTime R)
    (bound : ∀ x w, R x w → w.length ≤ p.eval x.length) :
    FixedVerifier (p+1) (padded R p) := by
  constructor
  · let T := List Bool × List Bool
    let a (t : T) := t.1
    let b (t : T) := t.2
    have left := WordTime.fst a b
    have right := WordTime.snd a b
    have u := right.skipPrefix
    have limit := (left.trans (WordTime.length a)).poly p
    have gap := limit.sub (u.trans (WordTime.length _))
    have canonical := (gap.putPrefix u).listEq right
    refine ((time.run left u).two canonical (· && ·)).congr (fun _ => rfl) ?_
    intro t
    apply congrArg (fun v => [v])
    apply Bool.eq_iff_iff.mpr
    rw [Bool.and_eq_true,truthBit_iff,decide_eq_true_eq,truthBit_iff,padded_iff]
    rfl
  · rintro x b ⟨w,hw,rfl⟩
    rw [padWitness_length (bound x w hw),eval_add,eval_one]

theorem VerifierTime.classes (time : VerifierTime R)
    (bound : ∀ x w, R x w → w.length ≤ p.eval x.length) :
    InNP (fun x => ∃ w, R x w) ∧ InSharpP (fun x => Nat.card {w // R x w}) := by
  have fixed := time.pad bound
  constructor
  · refine ⟨p+1,padded R p,fixed,?_⟩
    intro x
    constructor
    · rintro ⟨w,hw⟩
      exact ⟨_,w,hw,rfl⟩
    · rintro ⟨_,w,hw,_⟩
      exact ⟨w,hw⟩
  · refine ⟨p+1,padded R p,fixed,?_⟩
    intro x
    rw [eval_add,eval_one]
    exact Nat.card_congr (boundedWitness_equiv _ _ (bound x))

#print axioms VerifierTime.pad
#print axioms VerifierTime.classes

end Andreev.Bit
