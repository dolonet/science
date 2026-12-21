import FixedBound
import HitCount

namespace Andreev.Two

open Finset

variable {F K : Type} [Field F] [Field K] [Algebra F K] [Fintype F] [Fintype K]

structure SquareField (F K : Type) [Field F] [Field K] [Algebra F K]
    [Fintype F] [Fintype K] where
  card : Fintype.card K = Fintype.card F ^ 2
  σ : K ≃ₐ[F] K
  frob : ∀ t, σ t = t ^ Fintype.card F

theorem squareField (card : Fintype.card K = Fintype.card F ^ 2) :
    Nonempty (SquareField F K) := by
  obtain ⟨s,h,fix,_⟩ := Andreev.PowerDescent.exists_cardFrobenius (algebraMap F K)
  have invol : Function.Involutive s := by
    intro x
    rw [h,h,← pow_mul,← pow_two,← card,FiniteField.pow_card]
  let e : K ≃ₐ[F] K := {
    toFun := s
    invFun := s
    left_inv := invol
    right_inv := invol
    map_mul' := s.map_mul
    map_add' := s.map_add
    commutes' := fun x => DFunLike.congr_fun fix x }
  exact ⟨card,e,h⟩

variable (q : SquareField F K)

theorem SquareField.invol (x : K) : q.σ (q.σ x) = x := by
  rw [q.frob,q.frob,← pow_mul,← pow_two,← q.card,FiniteField.pow_card]

theorem SquareField.fixed {x : K} : q.σ x = x ↔ ∃ a : F, algebraMap F K a = x := by
  refine ⟨fun h => Andreev.PowerDescent.exists_preimage_of_pow_card_eq
    (algebraMap F K) ((q.frob x).symm.trans h),?_⟩
  rintro ⟨a,rfl⟩
  exact q.σ.commutes a

variable [DecidableEq K]

def SquareField.pool (r : Reflection F) : Finset K :=
  univ.filter (fun t => (r.map (algebraMap F K)).hits t (q.σ t) ∧ q.σ t ≠ t)

theorem SquareField.pool_card (r : Reflection F) :
    Fintype.card F ≤ (q.pool r).card + 2 := by
  let R := r.map (algebraMap F K)
  have h := hit_count q.card q.σ.toAlgHom.toRingHom q.frob R
    (q.σ.commutes _) (q.σ.commutes _) (q.σ.commutes _)
  have sub : (univ.filter (fun t => R.hits t (q.σ t))) ⊆
      q.pool r ∪ (univ.filter (fun t => R.hits t t)) := by
    intro t ht
    have H := (mem_filter.mp ht).2
    by_cases eq : q.σ t = t
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, by rwa [eq] at H⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,H,eq⟩)
  exact h.trans ((card_le_card sub).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left R.fixed_bound _)))

theorem SquareField.partner (r : Reflection F) {t : K} (h : t ∈ q.pool r) :
    q.σ t ∈ q.pool r ∧ q.σ t ≠ t := by
  obtain ⟨_,hit,ne⟩ := mem_filter.mp h
  refine ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,ne⟩
  rw [q.invol]
  exact ⟨Reflection.symm _ hit,ne.symm⟩

#print axioms squareField
#print axioms SquareField.invol
#print axioms SquareField.fixed
#print axioms SquareField.pool_card
#print axioms SquareField.partner

end Andreev.Two
