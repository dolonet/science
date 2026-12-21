import OrbitLinks

namespace Andreev.Marked

open Andreev.Routing Andreev.Word

variable {K L : Type} [Field K] [Field L]

private theorem map_turn (e : K ≃+* L) (a : K) (x : Option K) :
    Option.map e (turn a x) = turn (e a) (Option.map e x) := by
  classical
  cases x with
  | none => simp [turn]
  | some x =>
    by_cases h : x = a
    · subst x
      simp [turn]
    · have he : e x ≠ e a := fun h' => h (e.injective h')
      simp [turn, h, he, Andreev.CubicFiber.tau, map_div₀]

/-- Transport endpoints along a field isomorphism, preserving their side. -/
def sendVertex (e : K ≃+* L) :
    (Finset (Option K) ⊕ Finset (Option K)) ↪ (Finset (Option L) ⊕ Finset (Option L)) :=
  let f := e.toEquiv.toEmbedding.optionMap
  let g : Finset (Option K) ↪ Finset (Option L) := ⟨Finset.map f, Finset.map_injective f⟩
  g.sumMap g

variable [DecidableEq K] [DecidableEq L]

private theorem map_orb (e : K ≃+* L) (a : K) (x : Option K) :
    (orb a x).map e.toEquiv.toEmbedding.optionMap = orb (e a) (Option.map e x) := by
  simp only [orb, Finset.map_insert, Finset.map_singleton, Function.Embedding.optionMap_apply]
  change {Option.map e x, Option.map e (turn a x), Option.map e (turn a (turn a x))} = _
  rw [map_turn, map_turn e a (turn a x), map_turn]

theorem send_left (e : K ≃+* L) (x : Option K) :
    sendVertex e (LEnd x) = LEnd (Option.map e x) := by
  change Sum.inl ((orb 1 x).map e.toEquiv.toEmbedding.optionMap) =
    Sum.inl (orb 1 (Option.map e x))
  rw [map_orb, map_one]

theorem send_right (e : K ≃+* L) (c : K) (x : Option K) :
    sendVertex e (REnd c x) = REnd (e c) (Option.map e x) := by
  exact congrArg Sum.inr (map_orb e c x)

#print axioms Andreev.Marked.sendVertex
#print axioms Andreev.Marked.send_left
#print axioms Andreev.Marked.send_right

end Andreev.Marked
