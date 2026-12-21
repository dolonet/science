import FlagVerifier
import FlagBijection
import OffsetTime
import TableEntries

namespace Andreev.Bit

open Andreev.Network Andreev.Unroll Andreev.Projection Polynomial

variable {p : Polynomial ℕ} {R : BitRelation}

/-- A circuit generator with one extra, explicitly known, accepting input. -/
theorem flagged_circuits (h : FixedVerifier p R) :
    ∃ (s : List Bool → ℕ) (c : ∀ x : List Bool, RawCircuit (p.eval x.length + 1) (s x)),
      WordTime id (fun x => circuitWord (c x)) ∧
      ∀ x, (c x).accepted (zeroAssignment _) ∧
        ∀ w, (c x).accepted w ↔ flagged p R x (List.ofFn w) := by
  let family (n : List Bool → ℕ) :=
    ∃ (s : List Bool → ℕ) (c : ∀ x : List Bool, RawCircuit (n x) (s x)),
      WordTime id (fun x => circuitWord (c x)) ∧
      ∀ x w, (c x).accepted w ↔ flagged p R x (List.ofFn w)
  have gen : family (fun x => (p+1).eval x.length) :=
    verifier_circuits (p+1) (flagged_fixed h).1
  have he : (fun x : List Bool => (p+1).eval x.length) =
      fun x => p.eval x.length + 1 := by funext x; rw [eval_add,eval_one]
  rw [he] at gen
  obtain ⟨s,c,time,ok⟩ := gen
  exact ⟨s,c,time,fun x => ⟨(ok x _).mpr (flagged_zero p R x),ok x⟩⟩

theorem flag_offset {K : Type} [Field K] {q k : ℕ} (e : Fin q ≃ K)
    {x : List Bool} {P : (Fin (p.eval x.length+1) → Bool) → Prop}
    (w : ReadableTable K k P) (h : ∀ b, P b ↔ flagged p R x (List.ofFn b)) :
    let a : {a // P a} := ⟨zeroAssignment _, (h _).mpr (flagged_zero p R x)⟩
    let N := offsetMatrix e (entries e w) (forwardPoly w a)
    (∀ i, N (finProdFinEquiv (i,e.symm 0)) = true) ∧
      Nonempty ({g : BoundedPolynomial K k // Eligible e N true g} ≃
        {b : Fin (p.eval x.length) → Bool // R x (List.ofFn b)}) := by
  intro a N
  exact ⟨offset_zero e _ _ (forward_fits e w a),⟨(offsetEntries e w a).trans (flagEquiv h)⟩⟩

#print axioms flagged_circuits
#print axioms flag_offset

end Andreev.Bit
