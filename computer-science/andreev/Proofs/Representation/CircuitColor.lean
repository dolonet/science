import GraphTime
import GateColors

namespace Andreev.Network.Native

variable {n m : ℕ}

abbrev Vertices (n m : ℕ) := Vert (Wire n m) (Gate m)
abbrev Comparisons (n m : ℕ) := Edges (Wire n m) (Gate m) (Fin n)

def graph (c : RawCircuit n m) : Graph (Vertices n m) (Comparisons n m) (Fin n) :=
  wiring (compile c)

theorem graph_size (c : RawCircuit n m) :
    Fintype.card (Vertices n m) + Fintype.card (Comparisons n m) ≤ 2020 * (m + 1) := by
  have hn : n ≤ m := by
    have hi : Function.Injective c.input := by
      intro i j h
      have hh := c.input_node i
      rw [h, c.input_node j] at hh
      cases hh
      rfl
    simpa using Fintype.card_le_of_injective c.input hi
  have hs := compile_size c
  have hh := wiring_size (compile c)
  rw [Fintype.card_fin] at hh
  unfold Vertices Comparisons
  omega

private def passEquiv (c : RawCircuit n m) :
    {f // (graph c).Passes f} ≃ {f // Proper (compile c) f} :=
  (Equiv.refl _).subtypeEquiv (p := (graph c).Passes) (q := Proper (compile c))
    (wiring_passes (compile c))

noncomputable def graphEquiv (c : RawCircuit n m) :
    {f // (graph c).Passes f} ≃ {b // c.accepted b} :=
  ((passEquiv c).trans (Classical.choose (proper_equiv_full (compile c)))).trans
    (evaluationEquiv c)

theorem graph_read (c : RawCircuit n m) (f : {f // (graph c).Passes f}) (i : Fin n) :
    (graph c).hit f.val ((graph c).data i) = (graphEquiv c f).val i := by
  let N := compile c
  let e := Classical.choose (proper_equiv_full N)
  have he := (Classical.choose_spec (proper_equiv_full N)).1
  have h0 := (passEquiv c f).property.1 0
  have hx := he (passEquiv c f) (N.input i)
  change f.val (.inl 0) = (↑(0 : Fin 3).val : ZMod 3) at h0
  change f.val (.inr (.inl _)) = bit ((e (passEquiv c f)).val (N.input i)) at hx
  unfold graph
  rw [wiring_hit]
  change decide (f.val (.inr (.inl (N.input i))) ≠ f.val (.inl 0)) =
    (e (passEquiv c f)).val (N.input i)
  rw [h0,hx]
  cases (e (passEquiv c f)).val (N.input i) <;> decide

theorem graph_color (c : RawCircuit n m) (a : {b // c.accepted b}) :
    ((graphEquiv c).symm a).val = (compile c).paint (assignment c a.val) :=
  (Classical.choose_spec (proper_equiv_full (compile c))).2 ((evaluationEquiv c).symm a)

#print axioms graph
#print axioms graph_size
#print axioms graphEquiv
#print axioms graph_read
#print axioms graph_color

end Andreev.Network.Native
