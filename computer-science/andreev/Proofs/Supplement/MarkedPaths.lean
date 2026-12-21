import MarkedModel
import Wiring

namespace Andreev.Marked

open Andreev.Network

private abbrev nandEdge {W G I : Type} (g : G) (i : Fin 11) : Edges W G I :=
  .inr (.inr (.inr (.inr (g, i))))

private abbrev wire {W G : Type} (w : W) : Vert W G := .inr (.inl w)

private abbrev internal {W G : Type} (g : G) (i : Fin 4) : Vert W G :=
  .inr (.inr (g, i))

/-- Keep the middle edge of each designated NAND path and contract its two end edges. -/
theorem nand_model {V E I W G : Type} [Fintype E] (H : Graph V E I) (N : Net W G V)
    (inp : Function.Injective N.input) (gate : E ↪ G)
    (left : ∀ e, N.left (gate e) = N.input (H.src e))
    (right : ∀ e, N.right (gate e) = N.input (H.dst e)) :
    Nonempty (Model H (wiring N).src (wiring N).dst (3 * Fintype.card E)) := by
  let vertex : V ⊕ E ⊕ E → Vert W G
    | .inl x => wire (N.input x)
    | .inr (.inl e) => internal (gate e) 3
    | .inr (.inr e) => internal (gate e) 1
  let edge : E ⊕ E ⊕ E → Edges W G V
    | .inl e => nandEdge (gate e) 10
    | .inr (.inl e) => nandEdge (gate e) 8
    | .inr (.inr e) => nandEdge (gate e) 5
  let u : E ⊕ E ⊕ E → V ⊕ E ⊕ E
    | .inl e => .inl (H.src e)
    | .inr (.inl e) => .inr (.inr e)
    | .inr (.inr e) => .inl (H.dst e)
  let v : E ⊕ E ⊕ E → V ⊕ E ⊕ E
    | .inl e => .inr (.inl e)
    | .inr (.inl e) => .inr (.inl e)
    | .inr (.inr e) => .inr (.inr e)
  let place : E ↪ E ⊕ E ⊕ E := ⟨fun e => .inr (.inl e), by intro a b h; simpa using h⟩
  let owner : V ⊕ E ⊕ E → V
    | .inl x => x
    | .inr (.inl e) => H.src e
    | .inr (.inr e) => H.dst e
  refine ⟨{
    B := V ⊕ E ⊕ E
    T := E ⊕ E ⊕ E
    finite := inferInstance
    bound := ?_
    edge := ⟨edge, ?_⟩
    vertex := ⟨vertex, ?_⟩
    u := u
    v := v
    left := ?_
    right := ?_
    copy := {
      place := place
      owner := owner
      covers := fun x => ⟨.inl x, rfl⟩
      ends := fun _ => Or.inr ⟨rfl, rfl⟩
      same := ?_
      propagate := ?_ } }⟩
  · simp only [Fintype.card_sum]
    omega
  · rintro (a | a | a) (b | b | b) h <;>
      simp [edge, gate.injective.eq_iff, Fin.val_fin_lt] at h ⊢ <;> exact h
  · rintro (a | a | a) (b | b | b) h <;>
      simp [vertex, inp.eq_iff, gate.injective.eq_iff, Fin.val_fin_lt] at h ⊢ <;> exact h
  · rintro (e | e | e)
    · exact congrArg wire (left e).symm
    · rfl
    · exact congrArg wire (right e).symm
  · rintro (e | e | e) <;> rfl
  · rintro (e | e | e) contracted
    · rfl
    · exact (contracted ⟨e, rfl⟩).elim
    · rfl
  · intro P invariant
    have base (x : V ⊕ E ⊕ E) : P x ↔ P (.inl (owner x)) := by
      rcases x with x | e | e
      · exact Iff.rfl
      · exact (invariant (.inl e) (by rintro ⟨a, h⟩; cases h)).symm
      · exact (invariant (.inr (.inr e)) (by rintro ⟨a, h⟩; cases h)).symm
    intro x y sameOwner hx
    apply (base y).mpr
    rw [← sameOwner]
    exact (base x).mp hx

#print axioms Andreev.Marked.nand_model

end Andreev.Marked
