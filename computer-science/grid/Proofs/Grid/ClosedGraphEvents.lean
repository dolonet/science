import Grid.ClosedReplayLoop

/-! The graph replay's four fixed record shapes and the mathematical
edge event associated with each pair of labels. -/
namespace Grid.Closed.Graph
open Register Complexity.Stream LogGraph

def ReplayBase (M : LogGraph.Machine q a) (n : ℕ) (p : Bool) (k : ℕ) (v : Values 96) : Prop :=
  Configured M n v ∧ v 14 = 0 ∧ (p = true → v 56 = 2^k-1)

def baseSlots : List Slot := [2,5,6,7,8,9,10,11,12,13,14,56]

theorem base_preserved {M : LogGraph.Machine q a} {n : ℕ} {p : Bool} {k : ℕ} {v u : Values 96}
    (h : ∀ j ∈ baseSlots, u j = v j) (hb : ReplayBase M n p k v) : ReplayBase M n p k u := by
  simpa only [ReplayBase,Configured,PairRegisters,Radices,h 2 (by decide),h 5 (by decide),h 6 (by decide),
    h 7 (by decide),h 8 (by decide),h 9 (by decide),h 10 (by decide),h 11 (by decide),h 12 (by decide),
    h 13 (by decide),h 14 (by decide),h 56 (by decide)] using hb

theorem fields_data (j a b : Slot) (hj : j.val < 54) (ha : a.val < 54) (hb : b.val < 54) :
    IsPrintData (fields j a b) := fun r => by
  cases r
  · exact (by decide : (10 : ℕ) < 54)
  · exact (by decide : (14 : ℕ) < 54)
  · exact hj
  · exact ha
  · exact hb
  · exact (by decide : (14 : ℕ) < 54)

theorem fields_value (v : Values 96) (j a b : Slot) (h : v 14 = 0) :
    v ∘ fields j a b = load (v 10) 0 (v j) (v a) (v b) 0 := by
  funext r
  cases r <;> simp [fields,load,Function.comp_def,h]

def CheckedEdge (M : LogGraph.Machine q a) (bits : List Bool) (i j : ℕ) : Bool :=
  if hi : i < vertexCount M bits.length then
    if hj : j < vertexCount M bits.length then checkPair M bits.get ⟨i,hi⟩ ⟨j,hj⟩ else false
  else false

def edgeEvent (M : LogGraph.Machine q a) (bits : List Bool) (i j : ℕ) : List Record :=
  if CheckedEdge M bits i j then [(.graph,load (vertexCount M bits.length) 0 0 i j 0)] else []

def guardEvent (m j : ℕ) : List Record := [(.guard,load m 0 j 0 0 0)]

def startEvent (m : ℕ) : List Record := [(.start,load m 0 0 0 0 0)]

def endsEvent (m start : ℕ) : List Record := [(.ends,load m 0 0 start 0 0)]

theorem graph_refs (m i j : ℕ) (hi : i < m) (hj : j < m) :
    ∀ b ∈ code .graph, ∀ e ∈ b.pos ++ b.neg, e.eval (load m 0 0 i j 0) < m+3 := by
  intro b hb e he
  have H := List.mem_singleton.mp hb
  subst b
  simp only [code,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl|rfl
  all_goals simp only [inside,Expr.eval,load]; omega

theorem guard_refs (m i : ℕ) (hi : i < m+2) :
    ∀ b ∈ code .guard, ∀ e ∈ b.pos ++ b.neg, e.eval (load m 0 i 0 0 0) < m+3 := by
  intro b hb e he
  have H := List.mem_singleton.mp hb
  subst b
  simp only [code,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl|rfl
  all_goals simp only [inside,Expr.eval,load]; omega

theorem start_refs (m : ℕ) :
    ∀ b ∈ code .start, ∀ e ∈ b.pos ++ b.neg, e.eval (load m 0 0 0 0 0) < m+3 := by
  intro b hb e he
  simp only [code,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl <;>
    simp only [List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at he <;>
    rcases he with rfl|rfl
  all_goals simp only [stop,Expr.eval,load]; omega

theorem ends_refs (m s : ℕ) (h : s < m) :
    ∀ b ∈ code .ends, ∀ e ∈ b.pos ++ b.neg, e.eval (load m 0 0 s 0 0) < m+3 := by
  intro b hb e he
  simp only [code,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl <;>
    simp only [List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at he <;>
    rcases he with rfl|rfl
  all_goals simp only [inside,stop,Expr.eval,load]; omega

end Grid.Closed.Graph
