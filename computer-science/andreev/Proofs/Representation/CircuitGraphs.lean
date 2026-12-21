import GraphContract
import Compiler
import GateColors
import Wiring

namespace Andreev.Network

open DG285.Grid

/-- Each primary input gets a separate unrestricted comparison. -/
theorem circuit_graph {n s : ℕ} (c : Circuit n s) :
    ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (H : Graph V E (Fin n)),
      Fintype.card V + Fintype.card E ≤ 2020 * (s + 1) ∧ Models H c := by
  obtain ⟨W, G, w, g, N, hs, e, he⟩ := compile_circuit c
  have hi : Function.Injective c.input := by
    intro i j h
    have hh := c.input_node i
    rw [h, c.input_node j] at hh
    cases hh
    rfl
  have hn := Fintype.card_le_of_injective c.input hi
  rw [Fintype.card_fin, Fintype.card_fin] at hn
  refine ⟨Vert W G, Edges W G (Fin n), inferInstance, inferInstance, wiring N, ?_, ?_⟩
  · have hh := wiring_size N
    rw [Fintype.card_fin] at hh
    omega
  obtain ⟨g', hg⟩ := proper_equiv N
  let a := (Equiv.refl (Vert W G → ZMod 3)).subtypeEquiv
    (p := (wiring N).Passes) (q := Proper N) (wiring_passes N)
  refine ⟨(a.trans g').trans e, ?_⟩
  intro f i
  rw [wiring_hit]
  have h0 := (a f).property.1 0
  have hx := hg (a f) (N.input i)
  change f.val (.inl 0) = (↑(0 : Fin 3).val : ZMod 3) at h0
  change f.val (.inr (.inl _)) = _ at hx
  change _ = (e (g' (a f))).val i
  rw [h0, hx, he]
  cases (g' (a f)).val (N.input i) <;> decide

#print axioms circuit_graph

end Andreev.Network
