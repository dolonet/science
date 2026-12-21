import PacketNodes

namespace Andreev.Subfield

open Finset

variable {F K V : Type} [Field F] [Field K] [Algebra F K] [Fintype F] [Fintype K]
  [Fintype V] {r : ℕ} {q : Extension F K r} {a : Sites q V} (b : OrbitBasis a)

theorem OrbitBasis.t_inj : Function.Injective b.t := by
  intro j k h
  let first : Fin r := ⟨0, by have := q.length; omega⟩
  have hn : b.node (j, first) = b.node (k, first) := h
  exact congrArg Prod.fst (b.inj hn)

theorem OrbitBasis.w_inj : Function.Injective b.w := by
  intro j k h
  have hn : b.node (j, q.last) = b.node (k, q.last) := by
    simpa only [b.last_node] using h
  exact congrArg Prod.fst (b.inj hn)

theorem OrbitBasis.tw (j k : V × V) : b.t j ≠ b.w k := by
  intro h
  let first : Fin r := ⟨0, by have := q.length; omega⟩
  have hn : b.node (j, first) = b.node (k, q.last) :=
    h.trans (b.last_node k).symm
  have hl := congrArg (fun p : (V × V) × Fin r => p.2.val) (b.inj hn)
  change 0 = r - 1 at hl
  have := q.length
  omega

variable [DecidableEq K]

noncomputable def OrbitBasis.rows (g : Front a) : Finset K :=
  (g.A ∪ univ.image b.t) ∪ univ.image b.w

theorem OrbitBasis.rows_card (g : Front a) :
    (b.rows g).card = r * Fintype.card V ^ 2 + 2 * Fintype.card V ^ 2 := by
  have hat : Disjoint g.A (univ.image b.t) := disjoint_left.mpr fun _ hA ht => by
    obtain ⟨j, _, rfl⟩ := mem_image.mp ht
    exact b.t_out g j hA
  have haw : Disjoint g.A (univ.image b.w) := disjoint_left.mpr fun _ hA hw => by
    obtain ⟨j, _, rfl⟩ := mem_image.mp hw
    exact b.disjoint g hA (b.w_mem j)
  have htw : Disjoint (univ.image b.t) (univ.image b.w) :=
    disjoint_left.mpr fun _ ht hw => by
      obtain ⟨j, _, rfl⟩ := mem_image.mp ht
      obtain ⟨k, _, hk⟩ := mem_image.mp hw
      exact b.tw j k hk.symm
  rw [OrbitBasis.rows, card_union_of_disjoint (disjoint_union_left.mpr ⟨haw, htw⟩),
    card_union_of_disjoint hat, card_image_of_injective _ b.t_inj,
    card_image_of_injective _ b.w_inj, card_univ, Fintype.card_prod, g.size, pow_two]
  rw [two_mul, Nat.add_assoc]

#print axioms Andreev.Subfield.OrbitBasis.t_inj
#print axioms Andreev.Subfield.OrbitBasis.w_inj
#print axioms Andreev.Subfield.OrbitBasis.tw
#print axioms Andreev.Subfield.OrbitBasis.rows
#print axioms Andreev.Subfield.OrbitBasis.rows_card

end Andreev.Subfield
