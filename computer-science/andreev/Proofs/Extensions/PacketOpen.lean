import PacketLists

namespace Andreev.Subfield

open Function Finset Polynomial Andreev.Two Matrix

variable {F K V : Type} [Field F] [Field K] [Algebra F K] [Fintype F] [Fintype K]
  [Fintype V] {r : ℕ} {q : Extension F K r} {a : Sites q V}
  {b : OrbitBasis a} {g : Front a} [DecidableEq K] {t : Tune q}
  {M : Matrix V V F} (s : Setting b g t M)

theorem Setting.outside (P : V → F → F → Prop) {z : K} (hz : z ∉ b.rows g) (y : K) :
    y ∈ s.lists P z := by
  refine ⟨?_, fun h _ => (hz (b.front_mem g h)).elim, ?_, ?_⟩
  · intro i eq
    exact (hz (eq ▸ b.front_mem g (g.cover i))).elim
  · intro j eq
    exact (hz (eq ▸ b.row_t g j)).elim
  · intro j eq
    exact (hz (eq ▸ b.row_w g j)).elim

theorem Setting.front (P : V → F → F → Prop) {z : K} (hz : z ∈ g.A)
    (ne : ∀ i, a.x i ≠ z) (y : K) :
    y ∈ s.lists P z ↔ q.σ y = y := by
  refine ⟨fun h => h.2.1 hz ne, fun hy => ⟨?_, fun _ _ => hy, ?_, ?_⟩⟩
  · exact fun i eq => (ne i eq).elim
  · exact fun j eq => (b.t_out g j (eq.symm ▸ hz)).elim
  · exact fun j eq => (b.disjoint g hz (eq ▸ b.w_mem j)).elim

theorem Setting.at_t (P : V → F → F → Prop) (j : V × V) (y : K) :
    y ∈ s.lists P (b.t j) ↔ t.line y := by
  refine ⟨fun h => h.2.2.1 j rfl, fun hy => ⟨?_, ?_, fun _ _ => hy, ?_⟩⟩
  · exact fun i eq => (b.base_out i (eq.symm ▸ b.t_mem j)).elim
  · exact fun h _ => (b.t_out g j h).elim
  · exact fun k eq => (b.tw j k eq.symm).elim

theorem Setting.at_w (P : V → F → F → Prop) (j : V × V) (y : K) :
    y ∈ s.lists P (b.w j) ↔ t.test (s.l j) y := by
  refine ⟨fun h => h.2.2.2 j rfl, fun hy => ⟨?_, ?_, ?_, ?_⟩⟩
  · exact fun i eq => (b.base_out i (eq.symm ▸ b.w_mem j)).elim
  · exact fun h _ => (b.disjoint g h (b.w_mem j)).elim
  · exact fun k eq => (b.tw k j eq).elim
  · intro k eq
    rwa [b.w_inj eq]

#print axioms Andreev.Subfield.Setting.outside
#print axioms Andreev.Subfield.Setting.front
#print axioms Andreev.Subfield.Setting.at_t
#print axioms Andreev.Subfield.Setting.at_w

end Andreev.Subfield
