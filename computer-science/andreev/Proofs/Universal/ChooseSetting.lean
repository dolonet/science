import FixedSolution
import PacketMatrix

namespace Andreev.Subfield

open Function Matrix

variable {F K V : Type} [Field F] [Field K] [Algebra F K] [Fintype F] [Fintype K]
  [Fintype V] {r : ℕ} {q : Extension F K r} {a : Sites q V}
  (b : OrbitBasis a) (g : Front a) [DecidableEq K] (t : Tune q)

theorem OrbitBasis.configure (rank : LinearIndependent K (b.effect g t)) (M : Matrix V V F) :
    ∃ s : Setting b g t M, ∀ z, b.system g t *ᵥ z = b.rhs g t M ↔ z = s.l := by
  obtain ⟨l,fix,eq⟩ := q.fixed_solution (b.system g t) rank
    (fun ij j => b.effect_fixed g t j ij) (b.rhs g t M) (b.rhs_fixed g t M)
  exact ⟨⟨l,fix,(eq l).mpr rfl⟩,eq⟩

theorem OrbitBasis.all_matrices :
    ∃ t : Tune q, LinearIndependent K (b.effect g t) ∧
      ∀ M : Matrix V V F, Nonempty (Setting b g t M) := by
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp a.pos
  obtain ⟨γ,hg⟩ := q.tr_one
  obtain ⟨t,_,_,rank⟩ := b.usable g (b.full (i,i)).moved hg
  refine ⟨t,rank,fun M => ?_⟩
  obtain ⟨s,_⟩ := b.configure g t rank M
  exact ⟨s⟩

#print axioms OrbitBasis.configure
#print axioms OrbitBasis.all_matrices

end Andreev.Subfield
