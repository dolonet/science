import Grid.CookTableauNormalize
import Grid.ThreeMatchingGenerated
import Grid.SignedReductions

/-! Composition from binary input to the two target formats.
The budgeted problem receives an explicit table. The membership problem
receives a signed DNF and recognizes the complement. -/
namespace Grid.Complexity.Targets
open CookTableau ThreeSAT ThreeMatching

def clauseBudget (q a r n T : ℕ) :=
  let B := band n T
  tableauBound q a (r+a) T B * (3 * maxWidth q a (r+a) B + 2)

def variableBudget (q a r n T : ℕ) :=
  let B := band n T
  baseVariables q a (r+a) T B + tableauBound q a (r+a) T B * (maxWidth q a (r+a) B + 1)

def tableBudget (k : ℕ) := 1024 * (1 + 18*k*(k+1))^6
def ruleBudget (k : ℕ) := 6*k*(k+1) + 256 * (1 + 18*k*(k+1))^6

variable {q a r m k : ℕ}

def arity (_ : Formula m k) := m
def size (_ : Formula m k) := k

theorem limits (M : Machine q a r) (encode : Bool → Fin a) (x : List Bool) (T : ℕ) :
    let F := reduceBounded M (x.map encode) T
    arity F ≤ variableBudget q a r x.length T ∧ size F ≤ clauseBudget q a r x.length T := by
  have hm := reduction_variable_bound M.padded (x.map encode) T
  have hk := reduction_clause_bound M.padded (x.map encode) T
  rw [← (show (x.map encode).length = x.length by simp)]
  exact ⟨hm,hk⟩

theorem table_limits (F : Formula m k) {K : ℕ} (h : k ≤ K) :
    (generatedRowBits F).length ≤ tableBudget K ∧ (generatedRow F).2.2 ≤ ruleBudget K := by
  have hk := Nat.mul_le_mul h (Nat.succ_le_succ h)
  have hc : max 1 (18*k*(k+1)) ≤ 1 + 18*K*(K+1) := by
    rw [mul_assoc,mul_assoc]
    exact max_le (Nat.le_add_right ..) ((Nat.mul_le_mul_left _ hk).trans (Nat.le_add_left ..))
  obtain ⟨ht,hb⟩ := generated_row_bounds F
  have he := Nat.pow_le_pow_left hc 6
  refine ⟨ht.trans (Nat.mul_le_mul_left _ he),hb.trans
    (Nat.add_le_add ?_ (Nat.mul_le_mul_left _ he))⟩
  rw [mul_assoc,mul_assoc]
  exact Nat.mul_le_mul_left _ hk

def budgetYes (F : Formula m k) (full : Bool) :=
  let O := generatedRow F
  Certificate.Dictionary (Row.cells O.1) full
    (Row.rowTable (fun y => O.2.1 y = true)) O.2.2

theorem table_read (F : Formula m k) (i : Fin (2^(generatedRow F).1)) :
    (generatedRowBits F).get? i.val =
      some ((generatedRow F).2.1 (Tripartite.inputRow (generatedRow F).1 i)) := by
  simp [generatedRowBits,List.get?_map,i.isLt]

  exact ⟨i,List.get?_eq_some.mpr ⟨by simp,List.get_finRange _⟩,rfl⟩

def rowNo (F : Formula m k) (P : Prop) :=
  Stream.realizes (m+k+3) 2 2 3 (m+k+4) (Stream.recordsFormula F) P

def answers (F : Formula m k) (P : Prop) (N K : ℕ) :=
    (∀ full, P ↔ budgetYes F full) ∧ rowNo F (¬P) ∧
    (generatedRowBits F).length ≤ tableBudget K ∧ (generatedRow F).2.2 ≤ ruleBudget K ∧
    arity F + size F + 4 ≤ N + K + 4

theorem reduce_both (F : Formula m k) {P : Prop} (he : Sat F ↔ P)
    {N K : ℕ} (hm : arity F ≤ N) (hk : size F ≤ K) :
    answers F P N K := by
  obtain ⟨hl,hb⟩ := table_limits F hk
  have hr : rowNo F (¬P) := by
    rw [← he]
    exact Stream.unsat_reduction F
  exact ⟨fun full => he.symm.trans (generated_row_search_reduction F full),hr,hl,hb,
    Nat.add_le_add_right (Nat.add_le_add hm hk) _⟩

theorem two_targets (M : Machine q a r) (encode : Bool → Fin a)
    (c d : ℕ) {L : List Bool → Prop}
    (h : ∀ x, L x ↔ M.acceptsWithin (x.map encode) (c*(x.length+1)^d)) (x : List Bool) :
    let T := c*(x.length+1)^d
    let F := reduceBounded M (x.map encode) T
    answers F (L x) (variableBudget q a r x.length T) (clauseBudget q a r x.length T) :=
  reduce_both (reduceBounded M (x.map encode) (c*(x.length+1)^d))
    (cookLevin_of_polynomial_time M encode c d L h x)
    (limits M encode x (c*(x.length+1)^d)).1 (limits M encode x (c*(x.length+1)^d)).2

end Grid.Complexity.Targets
