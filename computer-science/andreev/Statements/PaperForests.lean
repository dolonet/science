import PaperGraphRouting

namespace Andreev.Paper

open Andreev.Bit Andreev.Bit.PaperGraph Andreev.Routing

theorem route_size (i : PaperGraph.Request) {n : ℕ}
    (hn : n ≤ Fintype.card (Port (Fin i.m)) * (2 * (34 * i.L + 1))) :
    (n : ℝ) ≤ 420 * i.N * Real.logb 2 i.q := by
  have ports : Fintype.card (Port (Fin i.m)) ≤ 3 * i.N := by
    simp [Port, PaperGraph.Request.N]
    omega
  have width : 34 * i.L + 1 ≤ 35 * i.L := by have := i.L_pos; omega
  have bound : n ≤ 210 * i.N * i.L := calc
    _ ≤ 3 * i.N * (2 * (35 * i.L)) :=
      hn.trans (Nat.mul_le_mul ports (Nat.mul_le_mul_left 2 width))
    _ = _ := by ring
  calc
    (n : ℝ) ≤ 210 * i.N * i.L := by exact_mod_cast bound
    _ ≤ 210 * i.N * (2 * Real.logb 2 i.q) :=
      mul_le_mul_of_nonneg_left i.L_le_two_log (by positivity)
    _ = _ := by ring

abbrev RoutingInput := {i : PaperGraph.Request // i.RoutingRoom}

/-- Lemma 5. The same algorithm writes the parameter, copy trees,
comparison edges and used addresses for every numbered graph. -/
theorem lemma5 :
    letI : ∀ i : RoutingInput, DecidableEq (AdjoinRoot i.val.f) := fun _ => Classical.decEq _
    ∃ (c : ∀ i : RoutingInput, AdjoinRoot i.val.f)
      (U : ∀ i : RoutingInput, Fin i.val.n → Finset (Option (AdjoinRoot i.val.f)))
      (f : ∀ i : RoutingInput, Fin i.val.m ↪ Option (AdjoinRoot i.val.f)),
      OrderTime (fun i : RoutingInput => i.val.q) (fun i => i.val.routingWord)
        (fun i => i.val.routingOutput (c i) (U i) (f i)) ∧
      ∀ i, c i ≠ 0 ∧ c i ^ 6 ≠ 1 ∧
        ForestPlacement i.val.graph (c i) (34 * i.val.L + 1) (U i) (f i) ∧
        ((kept (U i) (f i)).card : ℝ) ≤ 420 * i.val.N * Real.logb 2 i.val.q := by
  letI : ∀ i : RoutingInput, DecidableEq (AdjoinRoot i.val.f) := fun _ => Classical.decEq _
  obtain ⟨c,U,f,cost,valid⟩ :=
    PaperGraph.Request.routingOrder (fun i : RoutingInput => i.val) (fun i => i.property)
  refine ⟨c,U,f,cost,?_⟩
  intro i
  obtain ⟨hn,hc,h⟩ := valid i
  exact ⟨hn,hc,h,route_size i.val h.bound⟩

#print axioms route_size
#print axioms lemma5

end Andreev.Paper
