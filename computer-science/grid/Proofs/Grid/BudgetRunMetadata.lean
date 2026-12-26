import Grid.BudgetRunCompact
import Grid.CookBitSignedRunWords

/-! Indexed reads and edge-layout metadata with charged binary arithmetic. -/
namespace Grid.BudgetRun
open MatchCost Pipeline.Binary Complexity.CookTableau

def readBinaryIndex : List α → List Bool → Scan (Option α)
  | [], _ => ⟨none,1⟩
  | x::xs, bits =>
    let z := equal bits []
    if z.value then ⟨some x,z.visits+2⟩
    else
      let smaller := subtract false bits [true]
      let tail := readBinaryIndex xs smaller.value.word
      ⟨tail.value,z.visits+smaller.visits+tail.visits+3⟩

theorem readBinaryIndex_value (xs : List α) (bits : List Bool) :
    (readBinaryIndex xs bits).value = xs.get? (value bits) := by
  induction xs generalizing bits with
  | nil => simp [readBinaryIndex]
  | cons x xs ih =>
    cases h : value bits with
    | zero => simp [readBinaryIndex,equal_value,h]
    | succ j =>
      have hd := subtract_ordinary bits [true] (by simp [value_cons,h])
      simp only [value_cons,value_nil,Bool.toNat_true,Nat.mul_zero,Nat.add_zero,h,Nat.succ_sub_one] at hd
      simp only [readBinaryIndex,equal_value,value_nil,h,Nat.succ_ne_zero,decide_False,if_false,ih,hd,List.get?_cons_succ]

theorem readBinaryIndex_cost (xs : List α) (bits : List Bool) {W : ℕ}
    (hw : bits.length ≤ W) (hW : 1 ≤ W) :
    (readBinaryIndex xs bits).visits ≤ xs.length*(44*W+25)+1 := by
  induction xs generalizing bits with
  | nil => simp [readBinaryIndex]
  | cons x xs ih =>
    have hZ := equal_visits bits []
    have hD := subtract_visits false bits [true]
    have hE := subtract_length false bits [true]
    simp only [List.length_nil,Nat.add_zero,List.length_cons] at hZ hD hE
    have hT := ih (subtract false bits [true]).value.word (by rw [hE]; exact max_le hw hW)
    have hN : 0 ≤ xs.length*(44*W+25) := Nat.zero_le _
    simp only [readBinaryIndex,List.length_cons,Nat.succ_eq_add_one,Nat.add_mul,one_mul]
    split <;> dsimp only <;> omega

def wordsOfClause (c : WordClause) : List (List Bool) :=
  [c.1.1,c.2.1.1,c.2.2.1]

def occurrenceWords (cs : List WordClause) : Scan (List (List Bool)) :=
  Scan.bind cs (fun c => ⟨wordsOfClause c,4⟩)

theorem occurrenceWords_cost (cs : List WordClause) :
    (occurrenceWords cs).visits ≤ 9*cs.length+1 := by
  have H := Scan.bind_visits cs (fun c => ⟨wordsOfClause c,4⟩) 4 3 (fun _ _ => ⟨le_rfl,le_rfl⟩)
  simpa only [Nat.mul_comm cs.length] using H

theorem occurrenceWords_length (cs : List WordClause) :
    (occurrenceWords cs).value.length = 3*cs.length := by
  induction cs with
  | nil => rfl
  | cons z zs ih =>
    change (wordsOfClause z ++ (occurrenceWords zs).value).length = 3*(zs.length+1)
    rw [List.length_append,ih]
    simp only [wordsOfClause,List.length_cons,List.length_nil]
    omega

theorem occurrenceWords_fit (cs : List WordClause) {W : ℕ}
    (h : ∀ c ∈ cs, (c.1.1.length ≤ W ∧ c.2.1.1.length ≤ W ∧ c.2.2.1.length ≤ W))
    (w : List Bool) (hw : w ∈ (occurrenceWords cs).value) : w.length ≤ W := by
  simp only [occurrenceWords,Scan.bind_value] at hw
  obtain ⟨c,hc,hw⟩ := List.mem_bind.mp hw
  have hc' := h c hc
  simp only [wordsOfClause,List.mem_cons,List.mem_nil_iff,or_false] at hw
  rcases hw with rfl|rfl|rfl
  · exact hc'.1
  · exact hc'.2.1
  · exact hc'.2.2

structure EdgeMetadata where
  varWords : List (List Bool)
  clauseCount : List Bool
  ringSize : List Bool
  ports : List Bool
  side : List Bool

def prepareEdgeMetadata (cs : List WordClause) : Scan EdgeMetadata :=
  let names := occurrenceWords cs
  let compact := compactWords names.value
  let k := signedCountTo cs.length
  let n := signedCountTo compact.value.length
  let ring := add true k.value []
  let ports := multiply n.value ring.value
  let side := false :: ports.value
  ⟨⟨compact.value,k.value,ring.value,ports.value,side⟩,
    names.visits+compact.visits+k.visits+n.visits+ring.visits+ports.visits+cs.length+compact.value.length+5⟩

theorem prepareEdgeMetadata_values (cs : List WordClause) :
    let E := (prepareEdgeMetadata cs).value
    value E.clauseCount = cs.length ∧ value E.ringSize = cs.length+1 ∧
    value E.ports = E.varWords.length*(cs.length+1) ∧ value E.side = 2*value E.ports := by
  simp [prepareEdgeMetadata,add_value,multiply_value,value_cons]

theorem prepareEdgeMetadata_lengths (cs : List WordClause) :
    let E := (prepareEdgeMetadata cs).value
    E.varWords.length ≤ 3*cs.length ∧ E.clauseCount.length ≤ cs.length ∧
    E.ringSize.length ≤ cs.length+1 ∧ E.ports.length ≤ 7*cs.length+2 ∧ E.side.length ≤ 7*cs.length+3 := by
  let names := occurrenceWords cs
  let C := (compactWords names.value).value
  let k := (signedCountTo cs.length).value
  let n := (signedCountTo C.length).value
  let ring := (add true k []).value
  let p := (multiply n ring).value
  have hC : C.length ≤ 3*cs.length := (compactWords_length names.value).trans_eq (occurrenceWords_length cs)
  have hk : k.length ≤ cs.length := signedCountTo_length cs.length
  have hn : n.length ≤ C.length := signedCountTo_length C.length
  have hr := add_length true k []
  have hp := multiply_length n ring
  change C.length ≤ _ ∧ k.length ≤ _ ∧ ring.length ≤ _ ∧ p.length ≤ _ ∧ (false::p).length ≤ _
  simp only [List.length_nil,Nat.max_zero] at hr
  change ring.length ≤ k.length+1 at hr
  change p.length ≤ 2*n.length+ring.length+1 at hp
  simp only [List.length_cons]
  exact ⟨hC,hk,by omega,by omega,by omega⟩

end Grid.BudgetRun
