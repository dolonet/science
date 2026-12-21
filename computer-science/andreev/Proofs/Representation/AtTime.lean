import GrowTest
import OrbitLinks
import OrbitTime

namespace Andreev.Bit

open Andreev.Routing (AtVertex LEnd REnd orb orb_eq)

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {K V : I → Type} [∀ i, Field (K i)] [∀ i, DecidableEq (K i)]
  {e : ∀ i, Numbering (K i)} {v : ∀ i, Numbering (V i)}
  {U : ∀ i, V i → Finset (Option (K i))}
  {c : ∀ i, K i} {a : ∀ i, V i} {b : ∀ i, Option (K i)}

private theorem hitsOrbit (field : FieldTime x e) (hc : ValueTime x e c)
    (h : TestTime x (fun i => (v i).prod (e i).option) (fun i p => p.2 ∈ U i p.1))
    (ha : ValueTime x v a) (hb : ValueTime x (fun i => (e i).option) b) :
    WordTime x (fun i => [truthBit (∃ z ∈ U i (a i), z ∈ orb (c i) (b i))]) := by
  have first := field.turn hc hb
  have second := field.turn hc first
  have hit {z : ∀ i, Option (K i)} (hz : ValueTime x (fun i => (e i).option) z) :
      WordTime x (fun i => [truthBit (z i ∈ U i (a i))]) :=
    h.apply (ha.pair hz field.size.option)
  refine ((hit hb).truthOr ((hit first).truthOr (hit second))).congr (fun _ => rfl) ?_
  intro i
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [truthBit_iff, orb, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (h₀ | h₁ | h₂)
    · exact ⟨_, h₀, Or.inl rfl⟩
    · exact ⟨_, h₁, Or.inr (Or.inl rfl)⟩
    · exact ⟨_, h₂, Or.inr (Or.inr rfl)⟩
  · rintro ⟨_, hz, rfl | rfl | rfl⟩
    · exact Or.inl hz
    · exact Or.inr (Or.inl hz)
    · exact Or.inr (Or.inr hz)

/-- Test incidence with the left endpoint of the given address. -/
theorem FieldTime.atLeft (field : FieldTime x e) (hc : ValueTime x e c)
    (nz : ∀ i, c i ≠ 0)
    (h : TestTime x (fun i => (v i).prod (e i).option) (fun i p => p.2 ∈ U i p.1))
    (ha : ValueTime x v a) (hb : ValueTime x (fun i => (e i).option) b) :
    WordTime x (fun i => [truthBit (AtVertex LEnd (REnd (c i)) (U i (a i)) (LEnd (b i)))]) := by
  clear hc nz
  refine (hitsOrbit field field.one h ha hb).congr (fun _ => rfl) ?_
  intro i
  simp [AtVertex, LEnd, REnd, orb_eq one_ne_zero]

/-- Test incidence with the right endpoint of the given address. -/
theorem FieldTime.atRight (field : FieldTime x e) (hc : ValueTime x e c)
    (nz : ∀ i, c i ≠ 0)
    (h : TestTime x (fun i => (v i).prod (e i).option) (fun i p => p.2 ∈ U i p.1))
    (ha : ValueTime x v a) (hb : ValueTime x (fun i => (e i).option) b) :
    WordTime x (fun i => [truthBit
      (AtVertex LEnd (REnd (c i)) (U i (a i)) (REnd (c i) (b i)))]) := by
  refine (hitsOrbit field hc h ha hb).congr (fun _ => rfl) ?_
  intro i
  simp [AtVertex, LEnd, REnd, orb_eq (nz i)]

#print axioms FieldTime.atLeft
#print axioms FieldTime.atRight

end Andreev.Bit
