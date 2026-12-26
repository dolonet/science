import Grid.LogGraphReduction

/-! Word bounds for the streaming configuration-graph scan. The table
of instructions is fixed before the input arrives. -/
namespace Grid.LogGraph
open Finset Complexity.Stream
variable {states alphabet n : ℕ}

def Move.code : Move → Fin 3
  | .left => 0
  | .stay => 1
  | .right => 2

theorem Move.code_injective : Function.Injective Move.code := by
  intro a b h
  cases a <;> cases b <;> simp_all [Move.code,Fin.ext_iff]

def Instruction.code (u : Instruction states alphabet) :
    Fin states × Fin alphabet × Fin 3 × Fin 3 :=
  (u.state,u.write,u.inputMove.code,u.workMove.code)

theorem Instruction.code_injective :
    Function.Injective (Instruction.code (states:=states) (alphabet:=alphabet)) := by
  rintro ⟨q,a,i,j⟩ ⟨q',a',i',j'⟩ h
  simp only [Instruction.code,Prod.mk.injEq] at h
  obtain ⟨rfl,rfl,hi,hj⟩ := h
  cases Move.code_injective hi
  cases Move.code_injective hj
  rfl

theorem transition_bound (M : Machine states alphabet) (s : Fin states)
    (b : InputSymbol) (a : Fin alphabet) :
    (M.transition s b a).card ≤ 9 * states * alphabet := by
  rw [← card_image_of_injective _ Instruction.code_injective]
  exact (card_le_univ _).trans_eq (by simp; ring)

theorem tape_word (M : Machine states alphabet) {l : ℕ} (h : l ≤ workSize M n)
    (c : Fin (alphabet^l)) : c.val < 2^labelBits M n := by
  have ha := Nat.pow_le_pow_right (Nat.zero_lt_of_lt M.blank.isLt) h
  have hw := Nat.le_mul_of_pos_left (alphabet^workSize M n) (work_pos M n)
  have hi := Nat.le_mul_of_pos_left (workSize M n * alphabet^workSize M n)
    (show 0 < n+2 by omega)
  have hq := Nat.le_mul_of_pos_left ((n+2)*(workSize M n*alphabet^workSize M n))
    (Nat.zero_lt_of_lt M.initial.isLt)
  exact c.isLt.trans_le (ha.trans (hw.trans (hi.trans (hq.trans
    ((Nat.le_succ (configCount M n)).trans (labels_fit M n))))))

theorem pair_count_bound (M : Machine states alphabet) (n : ℕ) :
    (orderedPairs (vertexCount M n)).length ≤ (vertexBound M n)^2 := by
  rw [orderedPairs_length,pow_two]
  exact Nat.mul_le_mul (polynomial_vertices M n) (polynomial_vertices M n)

theorem instanceScale_bits (M : Machine states alphabet) (x : Fin n → Bool) :
    (instanceScale M x).size ≤ 2*labelBits M n+3 := by
  let V := vertexCount M n
  let B := labelBits M n
  let P := 2^(2*B)
  have hv := labels_fit M n
  have hp : V*V ≤ P := by
    refine (Nat.mul_le_mul hv hv).trans_eq ?_
    dsimp only [P,B]
    rw [← pow_add,two_mul]
  have hv' : V ≤ P :=
    (Nat.le_mul_of_pos_right V (Nat.succ_pos (configCount M n))).trans hp
  have he : (emittedGraph M x).length ≤ P := by
    refine (List.length_filter_le _ _).trans ?_
    rw [orderedPairs_length]
    exact hp
  have hpos : 1 ≤ P := Nat.one_le_pow _ 2 (by decide)
  apply Nat.size_le.mpr
  rw [pow_add]
  change V+(emittedGraph M x).length+4 < P*8
  omega

theorem exact_stack_bits (M : Machine states alphabet) (x : Fin n → Bool)
    (a : Record) (ha : a ∈ signedRecords M x) :
    fitsStack (2*labelBits M n+9) a := by
  intro b hb e he
  have hw := (signed_row_reduction M x).1
  obtain ⟨hp,hl⟩ := hw.2.2.2 a ha b hb e he
  exact ⟨hp,hl.trans_le (Nat.pow_le_pow_right (by decide)
    (Nat.add_le_add_right (instanceScale_bits M x) 6))⟩

end Grid.LogGraph
