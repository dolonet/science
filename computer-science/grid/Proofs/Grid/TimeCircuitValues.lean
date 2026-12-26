import Grid.TimeCircuitGates

namespace Grid.TimeCircuit
open Grid.Complexity.Guard
variable {S B T : ℕ}

def signal (C : LocalModel S B) (T : ℕ) (g : Fin (gateCount S B T)) : Bool :=
  run (C.circuit T) (gateCount S B T) g

theorem signal_node (C : LocalModel S B) (g : Address S B T) :
    signal C T (addrIndex S B T g) = (nodeGate C g).eval (signal C T) := by
  unfold signal
  rw [run_eval, gate_at]

theorem signal_const (C : LocalModel S B) (b : Bool) :
    signal C T (constId (S := S) (B := B) (T := T) b) = b :=
  signal_node C (Sum.inl b)

theorem signal_body (C : LocalModel S B) (t : Fin (T+1)) (p : Fin B) (a : Fin S)
    (k : Fin (slots S)) : signal C T (bodyId t p a k) = (bodyGate C t p a k).eval (signal C T) :=
  signal_node C (Sum.inr (Sum.inl (t,p,a,k)))

theorem signal_final (C : LocalModel S B) (j : Fin (B*S+1)) :
    signal C T (outId j) = (finalGate C T j).eval (signal C T) :=
  signal_node C (Sum.inr (Sum.inr j))

theorem signal_init (C : LocalModel S B) (p : Fin B) (a : Fin S) (k : Fin (slots S)) :
    signal C T (bodyId (0 : Fin (T+1)) p a k) = decide (C.initial p = a) := by
  rw [signal_body]
  simp [bodyGate, Gate.eval]

theorem signal_base (C : LocalModel S B) (t : Fin (T+1)) (ht : t.val ≠ 0) (p : Fin B) (a : Fin S) :
    signal C T (bodyId t p a (baseSlot S)) = false := by
  rw [signal_body, bodyGate, if_neg ht, baseSlot, Equiv.symm_apply_apply]
  rfl

theorem signal_branch (C : LocalModel S B) (t : Fin (T+1)) (ht : t.val ≠ 0)
    (p : Fin B) (a : Fin S) (j : Fin (triples S)) (f : Fin 3) :
    signal C T (bodyId t p a (branchSlot j f)) = (localGate C t p a j f).eval (signal C T) := by
  rw [signal_body, bodyGate, if_neg ht, branchSlot, Equiv.symm_apply_apply]

def actualAt (C : LocalModel S B) (t : ℕ) (p : Option (Fin B)) : Fin S :=
  (p.map (C.values t)).getD C.blank

def tripleAt (C : LocalModel S B) (t : ℕ) (p : Fin B) : Fin S × Fin S × Fin S :=
  (actualAt C t (C.left p), C.values t p, actualAt C t (C.right p))

def LayerCorrect (C : LocalModel S B) (t : Fin (T+1)) : Prop :=
  ∀ p a, signal C T (bodyId t p a (lastSlot S)) = decide (C.values t.val p = a)

theorem read_correct (C : LocalModel S B) (t : Fin (T+1)) (h : LayerCorrect C t)
    (p : Option (Fin B)) (a : Fin S) :
    signal C T (C.readId t p a) = decide (actualAt C t.val p = a) := by
  cases p with
  | none => exact signal_const C _
  | some p => exact h p a

def matchingTriple (C : LocalModel S B) (t : ℕ) (p : Fin B) (a : Fin S) (j : Fin (triples S)) : Prop :=
  let v := (tripleIndex S).symm j
  v = tripleAt C t p ∧ C.update v.1 v.2.1 v.2.2 = a

theorem branch_conjunction (C : LocalModel S B) (t : Fin (T+1)) (ht : t.val ≠ 0)
    (prior : LayerCorrect C (previousTime t)) (p : Fin B) (a : Fin S) (j : Fin (triples S)) :
    signal C T (bodyId t p a (branchSlot j 1)) = true ↔
      matchingTriple C (previousTime t).val p a j := by
  rw [signal_branch C t ht, localGate]
  have h0 : (1 : Fin 3).val ≠ 0 := by decide
  have h1 : (1 : Fin 3).val = 1 := rfl
  dsimp only
  rw [if_neg h0, if_pos h1]
  split
  · rename_i hu
    simp only [Gate.eval, Bool.and_eq_true, read_correct C _ prior]
    rw [signal_branch C t ht]
    have hz : (0 : Fin 3).val = 0 := rfl
    simp only [localGate, hz, if_pos rfl, Gate.eval, Bool.and_eq_true, read_correct C _ prior,
      decide_eq_true_eq, actualAt, Option.map, Option.getD, matchingTriple, hu, and_true]
    simp [tripleAt, actualAt, Prod.mk.injEq, Prod.ext_iff, and_assoc, eq_comm]
    rfl
  · rename_i hu
    simp [Gate.eval, matchingTriple, hu]

theorem branch_disjunction (C : LocalModel S B) (t : Fin (T+1)) (ht : t.val ≠ 0)
    (p : Fin B) (a : Fin S) (j : Fin (triples S)) :
    signal C T (bodyId t p a (branchSlot j 2)) =
      (signal C T (bodyId t p a (prevSlot j)) || signal C T (bodyId t p a (branchSlot j 1))) := by
  rw [signal_branch C t ht]
  have h0 : (2 : Fin 3).val ≠ 0 := by decide
  have h1 : (2 : Fin 3).val ≠ 1 := by decide
  simp [localGate, h0, h1, Gate.eval]

theorem branch_prefix (C : LocalModel S B) (t : Fin (T+1)) (ht : t.val ≠ 0)
    (prior : LayerCorrect C (previousTime t)) (p : Fin B) (a : Fin S)
    (i : ℕ) (hi : i < triples S) :
    signal C T (bodyId t p a (branchSlot ⟨i, hi⟩ 2)) = true ↔
      ∃ j : Fin (triples S), j.val ≤ i ∧ matchingTriple C (previousTime t).val p a j := by
  induction i with
  | zero =>
    rw [branch_disjunction C t ht, Bool.or_eq_true, branch_conjunction C t ht prior]
    have hp : prevSlot (⟨0,hi⟩ : Fin (triples S)) = baseSlot S := by simp [prevSlot]
    rw [hp, signal_base C t ht, Bool.false_eq_true, false_or]
    constructor
    · exact fun h => ⟨⟨0, hi⟩, le_rfl, h⟩
    · rintro ⟨j, hj, hm⟩
      have eq : j = ⟨0,hi⟩ := Fin.ext (Nat.eq_zero_of_le_zero hj)
      exact eq ▸ hm
  | succ i ih =>
    rw [branch_disjunction C t ht, Bool.or_eq_true, branch_conjunction C t ht prior]
    have hp : prevSlot (⟨i+1, hi⟩ : Fin (triples S)) = branchSlot ⟨i, by omega⟩ 2 := by
      simp [prevSlot]
    rw [hp, ih (by omega)]
    constructor
    · rintro (⟨j, hj, hm⟩ | hm)
      · exact ⟨j, by omega, hm⟩
      · exact ⟨⟨i+1, hi⟩, le_rfl, hm⟩
    · rintro ⟨j, hj, hm⟩
      by_cases e : j.val = i+1
      · have eq : j = ⟨i+1,hi⟩ := Fin.ext e
        exact Or.inr (eq ▸ hm)
      · exact Or.inl ⟨j, by omega, hm⟩

theorem layers_correct (C : LocalModel S B) (i : ℕ) (hi : i ≤ T) :
    LayerCorrect C (⟨i, by omega⟩ : Fin (T+1)) := by
  induction i with
  | zero => intro p a; exact signal_init C p a _
  | succ i ih =>
    intro p a
    let t : Fin (T+1) := ⟨i+1, by omega⟩
    have e : previousTime t = ⟨i, by omega⟩ := by apply Fin.ext; simp [previousTime, t]
    have prev := ih (by omega)
    rw [← e] at prev
    have hS : 0 < S := (Nat.zero_le _).trans_lt C.blank.isLt
    have hN : 0 < triples S := by unfold triples; positivity
    have ht : t.val ≠ 0 := by simp [t]
    apply Bool.eq_iff_iff.mpr
    change signal C T (bodyId t p a (lastSlot S)) = true ↔
      decide (C.values t.val p = a) = true
    rw [last_slot_eq hN, branch_prefix C t ht prev, decide_eq_true_eq]
    constructor
    · rintro ⟨j, _, he⟩
      obtain ⟨eq, hu⟩ := he
      rw [eq] at hu
      have ei : (previousTime t).val = i := congrArg Fin.val e
      rw [ei] at hu
      exact hu
    · intro he
      let v := tripleAt C (previousTime t).val p
      let j := tripleIndex S v
      refine ⟨j, by have := j.isLt; omega, ?_⟩
      have ei : (previousTime t).val = i := congrArg Fin.val e
      change C.update (tripleAt C i p).1 (tripleAt C i p).2.1 (tripleAt C i p).2.2 = a at he
      simpa [matchingTriple, j, v, ei] using he

end Grid.TimeCircuit
