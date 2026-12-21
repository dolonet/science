import OddRules

namespace Andreev.OddPack

open Andreev.Bit

variable {F : Type} [Field F] {s d p : ℕ} [CharP F p]

theorem Layout.decoded [DecidableEq F] (g : Layout F p s d) (big : 2*s < 2^d)
    (w : Panel d) (f : Place s d → F) (h : g.accepts big w f) :
    ∃ x : Fin s → Bool, ∃ z : Records d, f = assignment x z := by
  have inputs (i : Fin s) : ∃ b : Bool, f (.inl i) = (b.toNat : F) :=
    (h (.inl i)).1
  have records (a : PackSite d) : ∃ r : SiteRecord d, f (.inr a) = code r := by
    obtain ⟨r, _, _, _, hr, _, _⟩ := h (.inr a)
    exact ⟨r, hr⟩
  choose x hx using inputs
  choose z hz using records
  refine ⟨x, z, funext ?_⟩
  intro i
  cases i with
  | inl i => exact hx i
  | inr a => exact hz a

theorem assignment_inj (room : 2^(16 * packSlots d + 1) ≤ p)
    {x y : Fin s → Bool} {z u : Records d}
    (e : (assignment x z : Place s d → F) = assignment y u) : x = y ∧ z = u := by
  constructor
  · funext i
    exact cast_bit_injective (F := F) (congrFun e (.inl i))
  · funext a
    exact code_inj (F := F) room (congrFun e (.inr a))

end Andreev.OddPack

#print axioms Andreev.OddPack.Layout.decoded
#print axioms Andreev.OddPack.assignment_inj
