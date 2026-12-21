import GateSolution
import PacketEquiv
import PadPolynomials
import FromSingleton

namespace Andreev.MatrixGate

open Andreev.Subfield Andreev.Projection Andreev.Bit DG285.Grid Matrix

variable {F K : Type} [Field F] [Field K] [Algebra F K] [Fintype F] [Fintype K]
  [DecidableEq K] {n s r k : ℕ} {q : Extension F K r} {a : Sites q (Fin s)}
  {b : OrbitBasis a} {g : Front a} {t : Tune q} {c : Circuit n s} {u : F}
  (S : Setting b g t (mat c u))

def address (a : Sites q (Fin s)) (c : Circuit n s) : Fin n ↪ K where
  toFun i := a.x (c.input i)
  inj' := by
    intro i j e
    have same := a.inj e
    have h := c.input_node i
    rw [same,c.input_node] at h
    cases h
    rfl

noncomputable def label (g : Front a) (b : OrbitBasis a) (t : Tune q)
    (c : Circuit n s) (Z : Finset K) (i : Fin n) (d : Bool) :=
  (rootProduct Z).eval (address a c i) * siteSymbol g b t (c.input i) (mark F c i d)

noncomputable def lists (Z : Finset K) :=
  paddedRow (b.rows g) Z (S.lists (rule c u))

theorem input_mem (b : OrbitBasis a) (g : Front a) (c : Circuit n s) (i : Fin n) :
    address a c i ∈ b.rows g := b.front_mem g (g.cover _)

theorem positive (g : Front a) : 0 < g.A.card := by
  rw [g.size]
  exact Nat.mul_pos (Nat.lt_of_lt_of_le Nat.zero_lt_two q.length) (Nat.pow_pos a.pos)

#print axioms address
#print axioms label
#print axioms lists
#print axioms input_mem
#print axioms positive

end Andreev.MatrixGate
