import TourParameters
import TourProjection
import GivenSquare
import FrameExists

namespace Andreev.Direct

open Andreev.Bit DG29.TraceControls DG29.NW Andreev.Projection DG285.Plane

theorem tour_field (n : ℕ) :
    ∃ (m : ℕ) (K : Type) (field : Field K) (finite : Fintype K),
      letI := field
      letI := finite
      Fintype.card K = 4^m ∧
        4^m ≤ 2^42*(n+2)^2*(Nat.clog 2 (n+2))^5 ∧
        ∀ (B : Type) [Field B],
          SimpleProjection B (nisanWigderson K B (johnson (Fintype.card K))) (HC B n) := by
  classical
  obtain ⟨hd, width, m, r, size, marker, room, low, high, upper⟩ :=
    tour_parameters (M := n+2) (by omega)
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let K := GaloisField 2 (2*m)
  have card : Fintype.card K = 4^m := by
    change Fintype.card (GaloisField 2 (2*m)) = _
    rw [GaloisField.card 2 (2*m) (by omega), pow_mul]
    rfl
  letI : CharP K 2 := binary_char_of_order card
  letI : Algebra Bit K := ZMod.algebra _ _
  let F := GaloisField 2 m
  obtain ⟨algebra, _, ⟨square⟩, baseCard⟩ := binary_square card
  letI : Algebra F K := algebra
  obtain ⟨frame⟩ := BitFrame.exists_frame F baseCard
  refine ⟨m, K, inferInstance, inferInstance, card, upper, ?_⟩
  intro B _
  have roomF : 4 * readLength (Nat.clog 2 (n+2)) ≤ Fintype.card F :=
    baseCard.symm ▸ room
  have highK : johnson (Fintype.card K) + readLength (Nat.clog 2 (n+2)) + 1 ≤
      Fintype.card K := by simpa only [card] using high
  have lowK : readLength (Nat.clog 2 (n+2)) ≤ johnson (Fintype.card K) + 1 := by
    rw [card]
    exact low.trans (Nat.le_succ _)
  exact tour_projection frame K square.card hd width size marker roomF lowK highK
    (0 : Vert n) B

#print axioms Andreev.Direct.tour_field

end Andreev.Direct
