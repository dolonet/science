import PrescribedTime

namespace Andreev.Paper

open Andreev.Network Andreev.Bit Andreev.Projection

variable {K : Type} [Field K] {k n : ℕ} {accepts : (Fin n → Bool) → Prop}

/-- All polynomials of degree at most k meeting the table at every row. -/
abbrev Solutions (T : ReadableTable K k accepts) :=
  {f : BoundedPolynomial K k // ∀ a, T.matrix a (f.val.eval a) = true}

/-- Membership in the requested list at each data row. Each list may
contain any number of symbols, including none. -/
def Reads (T : ReadableTable K k accepts) (x : Fin n → Bool) (f : Solutions T) : Prop :=
  ∀ j, f.val.val.eval (T.address j) ∈ T.symbols j (x j)

/-- Exact representation, including unused symbols and rejected inputs. -/
structure Represents (T : ReadableTable K k accepts) : Prop where
  distinct : Function.Injective T.address
  partition : ∀ i y, T.matrix (T.address i) y = true ↔
    y ∈ T.symbols i false ∨ y ∈ T.symbols i true
  disjoint : ∀ i, Disjoint (T.symbols i false) (T.symbols i true)
  all : ∀ f : Solutions T, Reads T (T.equiv f).val f
  accepting : ∀ x, accepts x → ∃! f, Reads T x f
  rejecting : ∀ x, ¬accepts x → ¬∃ f, Reads T x f

theorem represents (T : ReadableTable K k accepts) : Represents T := by
  have decode (x) (f : Solutions T) (hx : Reads T x f) : (T.equiv f).val = x := by
    funext j
    have read := T.reads f j
    have asked := hx j
    cases e : (T.equiv f).val j <;> cases b : x j <;> try rfl
    · rw [e] at read
      rw [b] at asked
      exact False.elim (Finset.disjoint_left.mp (T.disjoint j) read asked)
    · rw [e] at read
      rw [b] at asked
      exact False.elim (Finset.disjoint_left.mp (T.disjoint j) asked read)
  refine ⟨T.address.injective,T.partition,T.disjoint,T.reads,?_,?_⟩
  · intro x ok
    let a : {b // accepts b} := ⟨x,ok⟩
    refine ⟨T.equiv.symm a,?_,?_⟩
    · intro j
      have h := T.reads (T.equiv.symm a) j
      rw [T.equiv.apply_symm_apply] at h
      exact h
    · intro g hg
      apply T.equiv.injective
      rw [T.equiv.apply_symm_apply]
      exact Subtype.ext (decode x g hg)
  · rintro x reject ⟨f,hf⟩
    exact reject ((decode x f hf) ▸ (T.equiv f).property)

/-- Theorem 1. The first clause works over an arbitrary finite field.
For a prime and a monic irreducible modulus, the second clause gives one
construction across all promised inputs. RepresentationOrder times the
table, forward map and inverse map in q. BuildTime supplies the very same
matrix and forward map to the reductions in Corollary 1. -/
theorem theorem1 :
    (∀ {s n m k : ℕ}, 2 ≤ s → ∀ c : RawCircuit n m, m ≤ s →
      ∀ (K : Type) [Field K] [Fintype K],
      (48504000000 : ℝ) * s * Real.logb 2 (Fintype.card K) ≤
        min (k : ℝ) (Real.sqrt (Fintype.card K)) →
      k ≤ Fintype.card K / 3 → ∃ T : ReadableTable K k c.accepted, Represents T) ∧
    ∃ w : Construction, (∀ i, Represents (w i)) ∧
      RepresentationOrder (fun i : BuildInput => i) w ∧ BuildTime w := by
  constructor
  · intro s n m k hs c hm K _ _ h hu
    obtain ⟨T⟩ := prescribed_field hs c hm K h hu
    exact ⟨T,represents T⟩
  · obtain ⟨w,_,time,build⟩ := prescribed_time
    exact ⟨w,fun i => represents (w i),time,build⟩

#print axioms represents
#print axioms theorem1

end Andreev.Paper
