import Grid.GraphTapeOutput
import Grid.CircuitTapeArith

/-! Simultaneous working storage for the graph bit writer. The runtime
model has a read-only input head, fixed-width binary register words,
and a separate write-only output action. -/
namespace Grid.LogGraph.Tape
open Complexity.Stream
variable {states alphabet : ℕ}

private theorem component_bounds (M : Machine states alphabet) (n : ℕ) :
    states ≤ vertexCount M n ∧ n+2 ≤ vertexCount M n ∧
    workSize M n ≤ vertexCount M n ∧ alphabet^workSize M n ≤ vertexCount M n := by
  let S := workSize M n
  let A := alphabet^S
  have hs : 0 < S := work_pos M n
  have hA : 0 < A := Nat.pow_pos (Nat.zero_lt_of_lt M.blank.isLt)
  have hq : 0 < states := Nat.zero_lt_of_lt M.initial.isLt
  have hn : 0 < n+2 := by omega
  have hd : (n+2)*(S*A) ≤ configCount M n := Nat.le_mul_of_pos_left _ hq
  have hV : configCount M n ≤ vertexCount M n := Nat.le_succ _
  have hSA : S*A ≤ (n+2)*(S*A) := Nat.le_mul_of_pos_left _ hn
  exact ⟨(Nat.le_mul_of_pos_right _ (Nat.mul_pos hn (Nat.mul_pos hs hA))).trans hV,
    ((Nat.le_mul_of_pos_right _ (Nat.mul_pos hs hA)).trans hd).trans hV,
    ((Nat.le_mul_of_pos_right _ hA).trans (hSA.trans hd)).trans hV,
    ((Nat.le_mul_of_pos_left _ hs).trans (hSA.trans hd)).trans hV⟩

theorem scalar_words (M : Machine states alphabet) (x : List Bool) :
    let n := x.length
    let V := vertexCount M n
    let w := wordBits M n
    ∀ z ∈ [n,n+1,n+2,states,alphabet,M.factor,logWidth n,workSize M n,
      alphabet^workSize M n,V,V+1,V+2,V+3,w], z.size ≤ w := by
  dsimp only
  let n := x.length
  let V := vertexCount M n
  let w := wordBits M n
  obtain ⟨hq,hn,hs,hA⟩ := component_bounds M n
  have hα : alphabet ≤ V := by
    have hp := Nat.pow_le_pow_right (Nat.zero_lt_of_lt M.blank.isLt) (work_pos M n)
    rw [pow_one] at hp
    exact hp.trans hA
  have hc : M.factor ≤ V := (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans hs
  have hL : logWidth n ≤ V := (logWidth_le_input n).trans hn
  have hv : V+3 < 2^w := header_fits M x
  have hw : w < 2^w := (Nat.lt_succ_self _).trans_le (Estimates.twoPow _)
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  intro z hz
  apply Nat.size_le.mpr
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (show n ≤ V+3 by omega).trans_lt hv
  · exact (show n+1 ≤ V+3 by omega).trans_lt hv
  · exact (show n+2 ≤ V+3 by omega).trans_lt hv
  · exact (hq.trans (Nat.le_add_right ..)).trans_lt hv
  · exact (hα.trans (Nat.le_add_right ..)).trans_lt hv
  · exact (show M.factor ≤ V+3 by omega).trans_lt hv
  · exact (show logWidth n ≤ V+3 by omega).trans_lt hv
  · exact (show workSize M n ≤ V+3 by omega).trans_lt hv
  · exact (show alphabet^workSize M n ≤ V+3 by omega).trans_lt hv
  · exact (Nat.le_add_right ..).trans_lt hv
  · exact (show V+1 ≤ V+3 by omega).trans_lt hv
  · exact (show V+2 ≤ V+3 by omega).trans_lt hv
  · exact hv
  · exact hw

theorem raw_words (M : Machine states alphabet) (x : List Bool) (a : Raw M x.length) :
    ∀ z ∈ [a.1.val,a.2.1.val,a.2.2.1.val,a.2.2.2.val], z.size ≤ wordBits M x.length := by
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  have h := scalar_words M x
  dsimp only at h
  intro z hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact (Nat.size_le_size a.1.isLt.le).trans (h _ (by simp))
  · exact (Nat.size_le_size a.2.1.isLt.le).trans (h _ (by simp))
  · exact (Nat.size_le_size a.2.2.1.isLt.le).trans (h _ (by simp))
  · exact (Nat.size_le_size a.2.2.2.isLt.le).trans (h _ (by simp))

theorem suffix_radix_word (M : Machine states alphabet) (x : List Bool) {j : ℕ}
    (hj : j ≤ workSize M x.length) : (alphabet^j).size ≤ wordBits M x.length := by
  have h := scalar_words M x
  dsimp only at h
  exact (Nat.size_le_size (Nat.pow_le_pow_right (Nat.zero_lt_of_lt M.blank.isLt) hj)).trans
    (h _ (by simp))

theorem loop_words (M : Machine states alphabet) (x : List Bool) {a b : ℕ}
    (ha : a ≤ vertexCount M x.length+2) (hb : b ≤ vertexCount M x.length+2) :
    a.size ≤ wordBits M x.length ∧ b.size ≤ wordBits M x.length := by
  have h := scalar_words M x
  dsimp only at h
  exact ⟨(Nat.size_le_size ha).trans (h _ (by simp)),(Nat.size_le_size hb).trans (h _ (by simp))⟩

/-- A left-to-right input scan plus return to the origin. The current
suffix of the read-only input is represented by the head position. -/
def inputMoves (x : List Bool) (i : Fin x.length) : ℕ := 2*(i.val+1)

theorem input_seek (M : Machine states alphabet) (x : List Bool) (i : Fin x.length) :
    inputBit x i.val = x.get i ∧ inputMoves x i ≤ 2*x.length ∧
    (i.val+1).size ≤ wordBits M x.length := by
  have h := scalar_words M x
  dsimp only at h
  exact ⟨inputBit_eq x i,Nat.mul_le_mul_left _ i.isLt,
    (Nat.size_le_size i.isLt).trans (h _ (by simp))⟩

/-- This storage allocation uses 16 words for fixed parameters and the
two external loops, 16 for the decoded pair and digit/edge scans, 8
for arithmetic and carry, 4 for input scan, 34 for the signed stack,
6 for the current record, and 12 for expression and write cursors.
Arithmetic temporaries wider than a word use at most two of their
eight slots. The phase and finite Boolean flags get eight bits. -/
def workspaceBits (M : Machine states alphabet) (n : ℕ) := 96*wordBits M n+8

abbrev Workspace (M : Machine states alphabet) (n : ℕ) :=
  (Fin 96 → Fin (2^wordBits M n)) × Fin (2^8)

theorem workspace_card (M : Machine states alphabet) (n : ℕ) :
    Fintype.card (Workspace M n) = 2^workspaceBits M n := by
  simp only [Workspace,workspaceBits,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
    ← pow_mul,← pow_add]
  rw [Nat.mul_comm (wordBits M n)]

def workspaceConstant (M : Machine states alphabet) :=
  96*(2*(states+M.factor+1)+2*(alphabet*M.factor+2)+9)+8

theorem logarithmic_workspace (M : Machine states alphabet) (n : ℕ) :
    workspaceBits M n ≤ workspaceConstant M*logWidth n := by
  let C := states+M.factor+1
  let D := alphabet*M.factor+2
  let L := logWidth n
  have hL : 0 < L := Nat.succ_pos _
  have hC := Nat.le_mul_of_pos_right (96*(2*C+9)+8) hL
  change 96*(2*(C+D*L)+9)+8 ≤ (96*(2*C+2*D+9)+8)*L
  calc
    _ = (96*(2*C+9)+8)+96*(2*D)*L := by ring
    _ ≤ (96*(2*C+9)+8)*L+96*(2*D)*L := Nat.add_le_add_right hC _
    _ = _ := by ring

private theorem bind_length_bound {α β : Type} (L : List α) (f : α → List β)
    (K : ℕ) (h : ∀ a ∈ L, (f a).length ≤ K) : (L.bind f).length ≤ L.length*K := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.cons_bind,List.length_append,List.length_cons,Nat.succ_mul]
    exact (Nat.add_le_add (h a (List.mem_cons_self ..))
      (ih (fun u hu => h u (List.mem_cons_of_mem _ hu)))).trans_eq (Nat.add_comm ..)

theorem stream_length (M : Machine states alphabet) (x : List Bool) :
    (bitList M x).length ≤
      (2*wordBits M x.length+1) +
        (2*polynomialScale M x.length)*(2*(3*(wordBits M x.length+2)+1)) := by
  rw [bitList_eq,streamBits,List.length_append,rowHeader,List.length_append,ScanDigits.encode_length]
  have hr := bind_length_bound (signedRecords M x.get) (recordBits (wordBits M x.length))
    (2*(3*(wordBits M x.length+2)+1)) (fun r _ => record_length _ r)
  apply (Nat.add_le_add le_rfl (hr.trans
    (Nat.mul_le_mul_right _ (records_resource M x.get).1))).trans_eq
  simp only [ScanDigits.unary,List.length_append,List.length_replicate,List.length_cons,List.length_nil]
  omega

end Grid.LogGraph.Tape
