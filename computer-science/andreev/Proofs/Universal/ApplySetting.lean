import ReadCombination
import ChooseSetting
import PacketPair
import SitePlane

namespace Andreev.Subfield

open Function Finset Polynomial Andreev.Two Matrix

variable {F K V : Type} [Field F] [Field K] [Algebra F K] [Fintype F] [Fintype K]
  [Fintype V] {r : ℕ} {q : Extension F K r} {a : Sites q V}
  {b : OrbitBasis a} {g : Front a} [DecidableEq K] {t : Tune q}
  {M : Matrix V V F} (s : Setting b g t M)

noncomputable def siteSymbol (g : Front a) (b : OrbitBasis a) (t : Tune q) (i : V) :
    F × F →ₗ[F] K :=
  planeMap F t.β (nodalSlope g.A (a.x i)) (nodalValue b.B (a.x i))

theorem site_inj (g : Front a) (b : OrbitBasis a) (t : Tune q) (i : V) :
    Injective (siteSymbol g b t i) :=
  q.plane_injective t.moved (nodalSlope_ne_zero _ _) (nodalValue_ne_zero (b.base_out i))
    (g.scale_fixed i) (b.scale_fixed i)

def Setting.Fits (v : V → F) (Z : K[X]) : Prop :=
  Z ∈ degreeLT K g.A.card ∧
  (∀ i, ∃ c : F, Z.eval (a.x i) = siteSymbol g b t i (v i,c)) ∧
  (∀ z ∈ g.A, (∀ i, a.x i ≠ z) → q.σ (Z.eval z) = Z.eval z) ∧
  ∀ j, t.line (Z.eval (b.t j)) ∧ t.test (s.l j) (Z.eval (b.w j))

noncomputable def Setting.packet (f : K[X]) (j : V × V) :=
  t.read (s.l j) (f.eval (b.t j))

theorem Setting.second {v : V → F} {f p : K[X]}
    (hf : g.Data (fun i => algebraMap F K (v i)) f) (hp : b.Back (s.packet f) p) (i : V) :
    p.eval (a.x i) = nodalValue b.B (a.x i) * algebraMap F K ((M *ᵥ v) i) := by
  rw [mul_comm, ← div_eq_iff (nodalValue_ne_zero (b.base_out i))]
  rw [b.read_combination g t s.l (fun k => q.σ.commutes (v k)) hf hp]
  simp only [s.total, Matrix.mulVec, dotProduct, map_sum, _root_.map_mul]
  exact sum_congr rfl fun _ _ => mul_comm _ _

#print axioms site_inj
#print axioms Setting.Fits
#print axioms Setting.packet
#print axioms Setting.second

end Andreev.Subfield
