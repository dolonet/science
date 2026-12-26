import Grid.LogGraphLocal

/-! Composition with the signed row emitter. The next record depends on
one candidate ordered pair, rather than a stored list of edges. -/
namespace Grid.LogGraph
open Complexity.Stream
variable {states alphabet n : ℕ}

private def blankLoop (alphabet digit : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | l+1, acc => blankLoop alphabet digit l (acc*alphabet+digit)

private theorem constantTape_succ (digit : Fin alphabet) (l : ℕ) :
    ((tapeEquiv alphabet (l+1)) (fun _ => digit)).val =
      ((tapeEquiv alphabet l) (fun _ => digit)).val + alphabet^l*digit.val := rfl

private theorem blankLoop_spec (digit : Fin alphabet) (l acc : ℕ) :
    blankLoop alphabet digit.val l acc =
      acc*alphabet^l + ((tapeEquiv alphabet l) (fun _ => digit)).val := by
  induction l generalizing acc with
  | zero => simp [blankLoop,tapeEquiv]
  | succ l ih =>
    rw [blankLoop,ih,constantTape_succ,pow_succ]
    ring

private def blankCode (M : Machine states alphabet) (n : ℕ) :
    Fin (alphabet^workSize M n) :=
  ⟨blankLoop alphabet M.blank.val (workSize M n) 0,by
    rw [blankLoop_spec]
    simp⟩

private theorem blankCode_eq (M : Machine states alphabet) (n : ℕ) :
    blankCode M n = (tapeEquiv alphabet (workSize M n)) (fun _ => M.blank) := by
  apply Fin.ext
  change blankLoop alphabet M.blank.val (workSize M n) 0 = _
  rw [blankLoop_spec]
  simp

def firstLabel (M : Machine states alphabet) (n : ℕ) : Fin (vertexCount M n) :=
  (rawEquiv M n (M.initial,0,⟨0,work_pos M n⟩,blankCode M n)).succ

theorem firstLabel_eq (M : Machine states alphabet) (n : ℕ) :
    firstLabel M n = startLabel M n := by
  unfold firstLabel
  rw [blankCode_eq]
  rfl

def nextRecord (M : Machine states alphabet) (x : Fin n → Bool)
    (a b : Fin (vertexCount M n)) : Option Record :=
  if checkPair M x a b then some (.graph,load (vertexCount M n) 0 0 a.val b.val 0)
  else none

def signedRecords (M : Machine states alphabet) (x : Fin n → Bool) : List Record :=
  preamble (vertexCount M n) 0 ++
    ((.ends,load (vertexCount M n) 0 0 (firstLabel M n).val (sinkLabel M n).val 0) ::
      (orderedPairs (vertexCount M n)).filterMap (fun p => nextRecord M x p.1 p.2))

theorem signedRecords_eq (M : Machine states alphabet) (x : Fin n → Bool) :
    signedRecords M x = recordsGraph (emittedGraph M x) (startLabel M n) (sinkLabel M n) := by
  simp only [signedRecords,recordsGraph,firstLabel_eq,emittedGraph,List.cons.injEq,true_and,
    List.append_cancel_left_eq,← List.filterMap_eq_map,List.filterMap_filter]
  rfl

def instanceScale (M : Machine states alphabet) (x : Fin n → Bool) :=
  vertexCount M n+(emittedGraph M x).length+4

theorem signed_row_reduction (M : Machine states alphabet) (x : Fin n → Bool) :
    realizes (vertexCount M n+3) 1 1 2 (instanceScale M x) (signedRecords M x) (Accepts M x) := by
  rw [signedRecords_eq,instanceScale,emittedGraph_eq,← graph_path_iff]
  exact graph_reduction _ _ _

theorem list_input_reduction (M : Machine states alphabet) (x : List Bool) :
    realizes (vertexCount M x.length+3) 1 1 2
      (instanceScale M x.get) (signedRecords M x.get) (Accepts M x.get) :=
  signed_row_reduction M x.get

def polynomialScale (M : Machine states alphabet) (n : ℕ) :=
  vertexBound M n+(vertexBound M n)^2+4

theorem scale_bound (M : Machine states alphabet) (x : Fin n → Bool) :
    instanceScale M x ≤ polynomialScale M n := by
  rw [instanceScale,emittedGraph_eq]
  exact reduction_record_bound M x

theorem records_resource (M : Machine states alphabet) (x : Fin n → Bool) :
    (signedRecords M x).length ≤ 2*polynomialScale M n ∧
    charge (signedRecords M x) ≤ 68*polynomialScale M n ∧
    ∀ a ∈ signedRecords M x, fitsStack ((polynomialScale M n).size+6) a := by
  have hw := (signed_row_reduction M x).1
  have h := scale_bound M x
  refine ⟨hw.2.1.trans (Nat.mul_le_mul_left _ h),hw.2.2.1.trans (Nat.mul_le_mul_left _ h),
    fun a ha b hb e he => ?_⟩
  obtain ⟨hp,hl⟩ := hw.2.2.2 a ha b hb e he
  exact ⟨hp,hl.trans_le (Nat.pow_le_pow_right (by decide)
    (Nat.add_le_add_right (Nat.size_le_size h) 6))⟩

end Grid.LogGraph
