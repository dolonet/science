import Grid.LogGraphMachine

/-! Computable mixed-radix labels for configurations and a local edge
test used when scanning all ordered pairs of labels. -/
namespace Grid.LogGraph
open Finset
variable {states alphabet n : ℕ}

def tapeEquiv (alphabet : ℕ) : (l : ℕ) → (Fin l → Fin alphabet) ≃ Fin (alphabet^l)
  | 0 => by
      change (Fin 0 → Fin alphabet) ≃ Fin 1
      exact ⟨fun _ => 0,fun _ i => Fin.elim0 i,
        fun _ => funext (fun i => Fin.elim0 i),fun _ => Subsingleton.elim _ _⟩
  | l+1 => (Equiv.piFinSucc l _).trans
      ((Equiv.prodCongr (Equiv.refl _) (tapeEquiv alphabet l)).trans
        (finProdFinEquiv.trans (finCongr (pow_succ' alphabet l).symm)))

def configCount (M : Machine states alphabet) (n : ℕ) :=
  states*((n+2)*(workSize M n*alphabet^workSize M n))

def vertexCount (M : Machine states alphabet) (n : ℕ) := configCount M n+1

def configEquiv (M : Machine states alphabet) (n : ℕ) : Config M n ≃ Fin (configCount M n) :=
  let work : (Fin (workSize M n) × (Fin (workSize M n) → Fin alphabet)) ≃
      Fin (workSize M n*alphabet^workSize M n) :=
    (Equiv.prodCongr (Equiv.refl _) (tapeEquiv alphabet (workSize M n))).trans finProdFinEquiv
  let heads : (Fin (n+2) × (Fin (workSize M n) × (Fin (workSize M n) → Fin alphabet))) ≃
      Fin ((n+2)*(workSize M n*alphabet^workSize M n)) :=
    (Equiv.prodCongr (Equiv.refl _) work).trans finProdFinEquiv
  (Equiv.prodCongr (Equiv.refl _) heads).trans finProdFinEquiv

def nodeEquiv (M : Machine states alphabet) (n : ℕ) : Node M n ≃ Fin (vertexCount M n) where
  toFun a := match a with
    | none => ⟨0,Nat.zero_lt_succ _⟩
    | some a => (configEquiv M n a).succ
  invFun i := Fin.cases none (fun j => some ((configEquiv M n).symm j)) i
  left_inv a := by
    cases a with
    | none => rfl
    | some a => exact congrArg some ((configEquiv M n).symm_apply_apply a)
  right_inv i := by
    induction i using Fin.cases with
    | zero => rfl
    | succ i => exact congrArg Fin.succ ((configEquiv M n).apply_symm_apply i)

def localCheck (M : Machine states alphabet) (x : Fin n → Bool)
    (a b : Fin (vertexCount M n)) : Bool :=
  decide (Edge M x ((nodeEquiv M n).symm a) ((nodeEquiv M n).symm b))

theorem localCheck_true (M : Machine states alphabet) (x : Fin n → Bool)
    (a b : Fin (vertexCount M n)) :
    localCheck M x a b = true ↔ Edge M x ((nodeEquiv M n).symm a) ((nodeEquiv M n).symm b) :=
  decide_eq_true_iff _

def orderedPairs (n : ℕ) : List (Fin n × Fin n) :=
  (List.finRange n).bind (fun a => (List.finRange n).map (fun b => (a,b)))

def graphRecords (M : Machine states alphabet) (x : Fin n → Bool) :
    List (Fin (vertexCount M n) × Fin (vertexCount M n)) :=
  (orderedPairs (vertexCount M n)).filter (fun p => localCheck M x p.1 p.2)

theorem graph_mem (M : Machine states alphabet) (x : Fin n → Bool)
    (a b : Fin (vertexCount M n)) :
    (a,b) ∈ (graphRecords M x).toFinset ↔
      Edge M x ((nodeEquiv M n).symm a) ((nodeEquiv M n).symm b) := by
  have ha : (a,b) ∈ orderedPairs (vertexCount M n) := by
    unfold orderedPairs
    exact List.mem_bind.mpr ⟨a,List.mem_finRange a,List.mem_map.mpr ⟨b,List.mem_finRange b,rfl⟩⟩
  rw [List.mem_toFinset,graphRecords,List.mem_filter]
  exact ⟨fun h => (localCheck_true M x a b).mp h.2,fun h => ⟨ha,(localCheck_true M x a b).mpr h⟩⟩

private theorem reach_map {α β : Type} {r : α → α → Prop} {s : β → β → Prop}
    (f : α → β) (hf : ∀ a b, r a b → s (f a) (f b)) {u v : α}
    (h : Relation.ReflTransGen r u v) : Relation.ReflTransGen s (f u) (f v) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ h ih => exact Relation.ReflTransGen.tail ih (hf _ _ h)

def startLabel (M : Machine states alphabet) (n : ℕ) :=
  nodeEquiv M n (some (start M n))

def sinkLabel (M : Machine states alphabet) (n : ℕ) :=
  nodeEquiv M n none

theorem graph_path_iff (M : Machine states alphabet) (x : Fin n → Bool) :
    Complexity.Guard.path (graphRecords M x).toFinset (startLabel M n) (sinkLabel M n) ↔ Accepts M x := by
  let e := nodeEquiv M n
  rw [← sink_iff_accepts M x]
  constructor
  · intro h
    have hh := reach_map e.symm (fun a b => (graph_mem M x a b).mp) h
    simpa only [e,startLabel,sinkLabel,Equiv.symm_apply_apply] using hh
  · intro h
    exact reach_map e (fun a b hab => (graph_mem M x (e a) (e b)).mpr
      (by simpa only [e,Equiv.symm_apply_apply] using hab)) h

end Grid.LogGraph
