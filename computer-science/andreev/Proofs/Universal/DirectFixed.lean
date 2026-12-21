import PrivatePanel
import PadPolynomials
import LocalLists

namespace Andreev.Bit

open DG29.TraceControls Andreev.Two

/-- Changing the programmed bits leaves every row away from the pinned sites fixed. -/
theorem direct_static {F K Y : Type} [Field F] [Field K] [Algebra F K] [Algebra Bit F]
    [DecidableEq K] {m s d : ℕ} {T : Finset K}
    (S : RowSystem F K (PackPoint s d) Y (Fin s) (PackSite d ⊕ Fin s) T)
    (e : BitFrame F m) (big : 2*s < 2^d) (room : 22 * packSlots d + 5 ≤ m)
    (u : Compact.Tap s d → Bit) (pin : Fin s → Prop) (b c : Fin s → Bit)
    (Z : Finset K) (r : K) (miss : ∀ j, pin j → S.siteAddress (.inl j) ≠ r) :
    Andreev.paddedRow T Z (localLists S id (e.DirectRule big room u pin b)) r =
      Andreev.paddedRow T Z (localLists S id (e.DirectRule big room u pin c)) r := by
  have same : localLists S id (e.DirectRule big room u pin b) r =
      localLists S id (e.DirectRule big room u pin c) r := by
    ext v
    unfold localLists
    apply and_congr_left'
    apply forall_congr'
    intro a
    apply imp_congr_right
    intro addr
    cases a with
    | inl j =>
      have unpinned : ¬ pin j := fun h => miss j h addr
      simp [BitFrame.DirectRule, BitFrame.PrivateRule, unpinned]
    | inr j =>
      cases j <;> rfl
  simp only [Andreev.paddedRow, same]

#print axioms Andreev.Bit.direct_static

end Andreev.Bit
