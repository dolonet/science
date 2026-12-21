import PacketRows
import PacketUnique
import LineCondition
import TraceCondition

namespace Andreev.Subfield

open Function Finset Polynomial Andreev.Two Matrix

variable {F K V : Type} [Field F] [Field K] [Algebra F K] [Fintype F] [Fintype K]
  [Fintype V] {r : ℕ} {q : Extension F K r} {a : Sites q V}
  {b : OrbitBasis a} {g : Front a} [DecidableEq K] {t : Tune q}
  {M : Matrix V V F} (s : Setting b g t M)

def Setting.lists (P : V → F → F → Prop) (z : K) : Set K := {y |
  (∀ i, a.x i = z → ∃ d c, P i d c ∧ y = siteSymbol g b t i (d,c)) ∧
  (z ∈ g.A → (∀ i, a.x i ≠ z) → q.σ y = y) ∧
  (∀ j, b.t j = z → t.line y) ∧
  (∀ j, b.w j = z → t.test (s.l j) y)}

theorem OrbitBasis.front_mem (b : OrbitBasis a) (g : Front a) {z : K} (h : z ∈ g.A) :
    z ∈ b.rows g := mem_union_left _ (mem_union_left _ h)

theorem OrbitBasis.row_t (b : OrbitBasis a) (g : Front a) (j : V × V) :
    b.t j ∈ b.rows g :=
  mem_union_left _ (mem_union_right _ (mem_image_of_mem _ (mem_univ j)))

theorem OrbitBasis.row_w (b : OrbitBasis a) (g : Front a) (j : V × V) :
    b.w j ∈ b.rows g := mem_union_right _ (mem_image_of_mem _ (mem_univ j))

theorem Setting.site (P : V → F → F → Prop) (i : V) (y : K) :
    y ∈ s.lists P (a.x i) ↔ ∃ d c, P i d c ∧ y = siteSymbol g b t i (d,c) := by
  refine ⟨fun h => h.1 i rfl, fun h => ⟨?_,?_,?_,?_⟩⟩
  · intro j eq
    rwa [a.inj eq]
  · exact fun _ ne => (ne i rfl).elim
  · exact fun j eq => (b.base_out i (eq ▸ b.t_mem j)).elim
  · exact fun j eq => (b.base_out i (eq ▸ b.w_mem j)).elim

#print axioms Setting.lists
#print axioms OrbitBasis.front_mem
#print axioms OrbitBasis.row_t
#print axioms OrbitBasis.row_w
#print axioms Setting.site

end Andreev.Subfield
