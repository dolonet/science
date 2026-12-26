import Grid.FixedBudgetPredicates
import Grid.CookBitMatchingTable

/-! Connect the finite numeric tests to the established matching
table kernels. The coordinate order is the existing slot code. -/
namespace Grid.FixedBudget
open Tripartite MatchCost
open Pipeline.Binary

def eraseTriple {a : ℕ} (p : ThreeMatching.Triple a) : Triple :=
  (p.1.val,p.2.1.val,p.2.2.val)

def wire {a : ℕ} (L : List (ThreeMatching.Triple a)) : Input :=
  (a,L.map eraseTriple)

theorem wire_length {a : ℕ} (L : List (ThreeMatching.Triple a)) :
    (wire L).2.length = L.length := List.length_map ..

theorem edgeLists_exact {a : ℕ} (L : List (ThreeMatching.Triple a)) :
    edgeLists (wire L) = (setLists L).map (List.map Fin.val) := by
  simp only [edgeLists,wire,setLists,List.map_map,Function.comp_def]
  apply congrArg (List.map · L)
  funext t
  simp [edgeVertices,eraseTriple,finProdFinEquiv,Nat.add_comm,mul_comm]

theorem all_mapped {A B : Type} (l : List A) (f : A → B) (p : B → Bool) (q : A → Bool)
    (H : ∀ i, p (f i) = q i) : (l.map f).all p = l.all q := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [List.map_cons,List.all_cons,H,ih]

theorem any_mapped {A B : Type} (l : List A) (f : A → B) (p : B → Bool) (q : A → Bool)
    (H : ∀ i, p (f i) = q i) : (l.map f).any p = l.any q := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [List.map_cons,List.any_cons,H,ih]

theorem all_range_eq (n : ℕ) (p : ℕ → Bool) (q : Fin n → Bool)
    (H : ∀ i : Fin n, p i.val = q i) : (List.range n).all p = (List.finRange n).all q := by
  rw [← List.map_coe_finRange]
  exact all_mapped _ _ _ _ H

theorem any_range_eq (n : ℕ) (p : ℕ → Bool) (q : Fin n → Bool)
    (H : ∀ i : Fin n, p i.val = q i) : (List.range n).any p = (List.finRange n).any q := by
  rw [← List.map_coe_finRange]
  exact any_mapped _ _ _ _ H

def slotNum (n : ℕ) (j : Slots n) : ℕ := (slotCode n j).val

theorem slotFormula {n : ℕ} (j : Slots n) :
    slotNum n j = j.2.2.toNat+2*j.2.1.val+(2*codeWidth n)*j.1.val := by
  exact numericIndex_left j

theorem slot_decode {n : ℕ} (j : Slots n) :
    slotNum n j/(2*codeWidth n) = j.1.val ∧
      (slotNum n j/2)%codeWidth n = j.2.1.val ∧ (slotNum n j)%2 = j.2.2.toNat := by
  let c := j.2.1.val
  let w := codeWidth n
  let s := j.2.2.toNat
  let b := j.1.val
  have hw : 0 < w := Nat.zero_lt_succ _
  have hc : c < w := j.2.1.isLt
  have hs : s < 2 := Nat.succ_le_succ (toNat_bound j.2.2)
  have hz : slotNum n j = s+2*c+(2*w)*b := slotFormula j
  have hsmall : s+2*c < 2*w := by omega
  have hbits : slotNum n j = s + 2*(c+w*b) := by rw [hz]; ring
  refine ⟨?_,?_,?_⟩
  · rw [hz,Nat.add_mul_div_left _ _ (by omega : 0 < 2*w),Nat.div_eq_of_lt hsmall,zero_add]
  · rw [hbits,Nat.add_mul_div_left _ _ (by decide : 0 < 2),Nat.div_eq_of_lt hs,zero_add,
      Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hc]
  · rw [hbits,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hs]

theorem slots_values (n : ℕ) : (slots n).map (slotNum n) = List.range (6*codeWidth n) := by
  rw [slots,List.map_map,← List.map_coe_finRange]
  apply congrArg (List.map · (List.finRange (6*codeWidth n)))
  funext j
  simp [slotNum,Function.comp_def]

theorem slots_all_eq (x : Input) (p : ℕ → Bool) (q : Slots (vertices x) → Bool)
    (H : ∀ j, p (slotNum (vertices x) j) = q j) : (slotRange x).all p = (slots (vertices x)).all q := by
  rw [slotRange_exact,← slots_values]
  exact all_mapped _ _ _ _ H

theorem pointBit_exact {a : ℕ} (L : List (ThreeMatching.Triple a)) (v : Fin (3*a)) (j : Slots (3*a)) :
    pointBit (wire L) v.val (slotNum (3*a) j) = blockPoint ThreeMatching.blockPart v j := by
  have HB := blockPointBits_index (a:=a) v j
  simp only [blockPointBits_value,value_bits] at HB
  rw [← HB]
  have H := slot_decode j
  change (decide (v.val/a = slotNum (3*a) j/(2*(digitClock (wire L)).length)) &&
    (v.val.testBit ((slotNum (3*a) j/2)%(digitClock (wire L)).length) ==
      decide (slotNum (3*a) j%2 = 1))) = _
  rw [digitClock_len]
  change (decide (v.val/a = slotNum (3*a) j/(2*codeWidth (3*a))) &&
    (v.val.testBit ((slotNum (3*a) j/2)%codeWidth (3*a)) == decide (slotNum (3*a) j%2 = 1))) = _
  have hp : decide (j.2.2.toNat = 1) = j.2.2 := by cases j.2.2 <;> decide
  rw [H.1,H.2.1,H.2.2,hp]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]

theorem contains_exact {n : ℕ} (S : List (Fin n)) (v : Fin n) :
    contains (S.map Fin.val) v.val = S.any (fun j => j == v) := by
  apply any_mapped
  intro j
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,beq_iff_eq,Fin.ext_iff]

theorem covered_exact {a : ℕ} (L : List (ThreeMatching.Triple a)) (h : a ≤ L.length) :
    covered (wire L) = checkCover (setLists L) := by
  have hw : (wire L).1 ≤ (wire L).2.length := by
    change a ≤ (wire L).2.length
    rwa [wire_length]
  unfold covered checkCover
  rw [vertexRange_exact _ hw,edgeLists_exact]
  apply all_range_eq (3*a)
  intro v
  apply any_mapped
  intro S
  exact contains_exact S v

theorem coverage_needs_edges {a : ℕ} (L : List (ThreeMatching.Triple a))
    (h : checkCover (setLists L) = true) : a ≤ L.length := by
  have hall (v : Fin (3*a)) : v ∈ (setLists L).join := by
    have H := (List.all_eq_true.mp h) v (List.mem_finRange v)
    obtain ⟨S,hS,hV⟩ := List.any_eq_true.mp H
    obtain ⟨u,hu,huv⟩ := List.any_eq_true.mp hV
    exact List.mem_join.mpr ⟨S,hS,(eq_of_beq huv) ▸ hu⟩
  have he : (setLists L).join.toFinset = Finset.univ := by
    ext v
    exact ⟨fun _ => Finset.mem_univ _,fun _ => List.mem_toFinset.mpr (hall v)⟩
  have hlen : (setLists L).join.length = 3*L.length := by
    rw [setLists,List.length_join,List.map_map]
    simp [Function.comp_def,List.map_const,List.sum_replicate,Nat.mul_comm]
  have H := List.toFinset_card_le (setLists L).join
  rw [he,Finset.card_fin,hlen] at H
  omega

end Grid.FixedBudget
