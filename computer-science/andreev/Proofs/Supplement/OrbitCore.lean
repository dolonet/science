import JumpAll
import OrbitColumnSpan
import SameDenominator

namespace Andreev.Trace.Jump

open Polynomial FiniteDimensional Andreev.Bit

variable {K I J T : Type} [Field K] [Fintype K] [Fintype I] [Fintype J] [Fintype T]

theorem orbit_columns {F Y : Type} [Field F] [Algebra F K]
    [AddCommGroup Y] [Module F Y] {x : T → K}
    (l : OrbitRows (I := I) x) (r : OrbitRows (I := J) x)
    (ℓ : K →ₗ[F] Y) (hs : Function.Surjective ℓ)
    (S : Finset K[X]) (size : 2 * (3 * S.card + 4) ≤ Fintype.card K) :
    let U := labels F Y l.i r.i
    Submodule.span F (Fraction.col '' {z : Fraction x ℓ U | z.q ∉ S}) = U := by
  intro U
  have gen := orbit_fraction_span l r ℓ hs S size
  refine le_antisymm (Submodule.span_le.mpr ?_) (gen.ge.trans (Submodule.span_le.mpr ?_))
  · rintro _ ⟨z,_,rfl⟩
    exact z.mem
  · rintro _ ⟨j,hj,rfl⟩
    by_cases hz : fractionColumn l.a r.a x ℓ j = 0
    · rw [hz]
      exact Submodule.zero_mem _
    obtain ⟨mon,irr,deg,num,reg⟩ := fraction_spec l.a r.a x ℓ j hz
    have mem : fractionColumn l.a r.a x ℓ j ∈ U :=
      gen.le (Submodule.subset_span ⟨j,hj,rfl⟩)
    let z : Fraction x ℓ U :=
      ⟨fractionDen l.a r.a j, fractionNumPoly l.a r.a j, mon, irr, deg, num, reg, mem⟩
    exact Submodule.subset_span ⟨z,hj,rfl⟩

#print axioms Andreev.Trace.Jump.orbit_columns

/-- The exact linear encoding supplies the core data for the cap jump. -/
theorem orbit_core [Nonempty T] {p h u D : ℕ} [Fact p.Prime] [CharP K p]
    [Algebra (ZMod p) K]
    (x : T → K) (hx : Function.Injective x) (l : OrbitRows (I := I) x)
    (r : OrbitRows (I := J) x) (hq : Fintype.card K = p^h) (hu : 0 < u) (huh : u < h)
    (hc : 3 * finrank (ZMod p) (labels (ZMod p) (Fin u → ZMod p) l.i r.i) +
      Fintype.card T ≤ p^((h-1)/2))
    (hD : D+1 = (p-1)*(3 * finrank (ZMod p) (labels (ZMod p) (Fin u → ZMod p) l.i r.i) +
      Fintype.card T)) :
    Nonempty (Core p h D x (labels (ZMod p) (Fin u → ZMod p) l.i r.i)) := by
  let U := labels (ZMod p) (Fin u → ZMod p) l.i r.i
  let n := finrank (ZMod p) U
  have hn : 0 < n := (label_dim (ZMod p) hu l.i r.i).1
  have hh : 2 ≤ h := by omega
  have full : 2 * (3 * n + Fintype.card T) ≤ Fintype.card K := by
    rw [hq]
    exact twice_degree (Fact.out : p.Prime).one_lt (by omega) hc
  obtain ⟨η, ℓ, hs, he⟩ := read_map hq huh
  have span (S : Finset K[X]) (le : S.card < n) :
      Submodule.span (ZMod p) (Fraction.col '' {z : Fraction x ℓ U | z.q ∉ S}) = U := by
    have size : 2 * (3 * S.card + 4) ≤ Fintype.card K := by
      have := Fintype.card_pos (α := T)
      omega
    exact orbit_columns l r ℓ hs S size
  obtain ⟨f, hf, g, hg⟩ := greedy_basis U Fraction.q Fraction.col span
  exact from_basis x hx U (const_mem_labels l.i r.i) hn hq hh hc hD η ℓ he f hf g hg

#print axioms Andreev.Trace.Jump.orbit_core

end Andreev.Trace.Jump
