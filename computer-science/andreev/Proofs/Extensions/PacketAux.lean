import PacketLine
import PacketOpen

namespace Andreev.Subfield

open Function Finset Polynomial Andreev.Two Matrix

variable {F K V : Type} [Field F] [Field K] [Algebra F K] [Fintype F] [Fintype K]
  [Fintype V] {r : ℕ} {q : Extension F K r} {a : Sites q V}
  {b : OrbitBasis a} {g : Front a} [DecidableEq K] {t : Tune q}
  {M : Matrix V V F} (s : Setting b g t M)

theorem Setting.auxiliary (P : V → F → F → Prop) (hr : r = 2)
    {z : K} (hz : z ∈ b.rows g) (off : ∀ i, a.x i ≠ z) :
    ∃ L : K →ₗ[F] F, L ≠ 0 ∧ ∀ y, y ∈ s.lists P z ↔ L y = 0 := by
  obtain ⟨front,line,test⟩ := s.forms hr
  rcases mem_union.mp hz with h|h
  · rcases mem_union.mp h with h|h
    · obtain ⟨L,ne,eq⟩ := front
      exact ⟨L,ne,fun y => (s.front P h off y).trans (eq y)⟩
    · obtain ⟨j,_,rfl⟩ := mem_image.mp h
      obtain ⟨L,ne,eq⟩ := line
      exact ⟨L,ne,fun y => (s.at_t P j y).trans (eq y)⟩
  · obtain ⟨j,_,rfl⟩ := mem_image.mp h
    obtain ⟨L,ne,eq⟩ := test j
    exact ⟨L,ne,fun y => (s.at_w P j y).trans (eq y)⟩

#print axioms Setting.auxiliary

end Andreev.Subfield
