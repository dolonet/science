import DicksonClock
import DicksonExact
import ExtensionTable

namespace Andreev.Dickson

/-- Both comparison lists can be computed without representing an extension.
The reference embedding and character need only exist. -/
theorem inside_field (K : Type) [Field K] [Fintype K]
    (p : ℕ) [CharP K p] [Fact p.Prime] (hp : 5 ≤ p) :
    ∃ (E : Type) (_ : Field E) (_ : Fintype E) (e : K →+* E)
      (tw : Bool) (χ : Eˣ →* Multiplicative (ZMod 3)),
      Mode (Fintype.card K) (Fintype.card E) tw ∧ Kernel χ ∧
      (∀ j : ZMod 3, ∃ u : Eˣ, Multiplicative.toAdd (χ u) = j ∧
        Act (Fintype.card K) tw u) ∧
      (rows e tw χ false).card = order (Fintype.card K) tw / 6 + 1 ∧
      (rows e tw χ true).card = order (Fintype.card K) tw / 3 ∧
      (∀ z : K, (z ∈ rows e tw χ false ↔ 2 ≤ (fiber z).card) ∧
        (z ∈ rows e tw χ true ↔ (fiber z).card = 0)) := by
  obtain ⟨h2,h3⟩ := Andreev.Comparison.field_orbit_lists_char_ge_five K p hp
  by_cases split : Fintype.card K % 3 = 1
  · obtain ⟨χ,ker,onto⟩ := Andreev.PowerTest.exists_split_cubic_character rfl split
    have m : Mode (Fintype.card K) (Fintype.card K) false := .inl ⟨rfl,split,rfl⟩
    have sizes := m.sizes (RingHom.id _) ker h2
    exact ⟨K,inferInstance,inferInstance,RingHom.id _,false,χ,m,ker,onto,
      sizes.1,sizes.2.1,m.inside (RingHom.id _) ker h2⟩
  · obtain ⟨E,_,_,card,⟨e⟩⟩ := Andreev.Comparison.exists_card_sq_extension K
    have rem : Fintype.card K % 3 = 2 := by omega
    obtain ⟨χ,ker,onto⟩ := Andreev.PowerTest.exists_nonsplit_cubic_character card rem
    have m : Mode (Fintype.card K) (Fintype.card E) true := .inr ⟨rfl,rem,card⟩
    have sizes := m.sizes e ker h2
    exact ⟨E,inferInstance,inferInstance,e,true,χ,m,ker,onto,
      sizes.1,sizes.2.1,m.inside e ker h2⟩

#print axioms inside_field

end Andreev.Dickson
