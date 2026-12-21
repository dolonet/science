import PaperPathsDirect

namespace Andreev.Paper

open Andreev.Word Finset

variable {K : Type} [Field K]

/-- Adjacency in the graph of A and D, in either direction. -/
def DirectAdjacent (c : K) (x y : Option K) : Prop :=
  ∃ b, directStep c b x = y ∨ directStep c b y = x

/-- The full image followed by the images of every proper suffix. -/
noncomputable def halfVisits (c : K) (x : Option K) (w : List Bool) : List (Option K) :=
  List.ofFn (fun j : Fin (w.length + 1) => directWalk c (w.drop j.val) x)

@[simp] theorem halfVisits_nil (c : K) (x : Option K) : halfVisits c x [] = [x] := by
  simp [halfVisits, List.ofFn_succ, directWalk, invertLetters, walk]

theorem halfVisits_cons (c : K) (x : Option K) (b : Bool) (w : List Bool) :
    halfVisits c x (b :: w) = directWalk c (b :: w) x :: halfVisits c x w := by
  simp only [halfVisits, List.ofFn_succ, Fin.val_zero, List.drop_zero, Fin.val_succ,
    List.drop_succ_cons]

theorem halfVisits_length (c : K) (x : Option K) (w : List Bool) :
    (halfVisits c x w).length = w.length + 1 := List.length_ofFn _

theorem halfVisits_head (c : K) (x : Option K) (w : List Bool) :
    (halfVisits c x w).head? = some (directWalk c w x) := by
  cases w with
  | nil => simp [directWalk, invertLetters, walk]
  | cons b w => simp only [halfVisits_cons, List.head?_cons]

theorem halfVisits_tail (c : K) (x : Option K) (w : List Bool) :
    (halfVisits c x w).tail =
      List.ofFn (fun j : Fin w.length => directWalk c (w.drop (j.val + 1)) x) := by
  simp only [halfVisits, List.ofFn_succ, List.tail_cons, Fin.val_succ]

theorem halfVisits_last (c : K) (x : Option K) (w : List Bool) :
    (halfVisits c x w).getLast? = some x := by
  induction w with
  | nil => simp
  | cons b w ih =>
    rw [halfVisits_cons]
    cases w with
    | nil => simp
    | cons h t =>
      rw [halfVisits_cons, List.getLast?_cons_cons, ← halfVisits_cons]
      exact ih

theorem halfVisits_chain (c : K) (x : Option K) (w : List Bool) :
    (halfVisits c x w).Chain' (DirectAdjacent c) := by
  induction w with
  | nil => simp
  | cons b w ih =>
    cases w with
    | nil =>
      rw [halfVisits_cons, halfVisits_nil, directWalk_cons]
      exact List.Chain'.cons ⟨b, Or.inr rfl⟩ (by simp)
    | cons h t =>
      rw [halfVisits_cons, halfVisits_cons c x h t]
      exact List.Chain'.cons ⟨b, Or.inr (directWalk_cons c b (h :: t) x).symm⟩
        (by rwa [← halfVisits_cons])

/-- Follow the first word and reverse the second, counting their common
image only once when the two words meet. -/
noncomputable def directRoute (c : K) (x y : Option K) (w v : List Bool) : List (Option K) :=
  (halfVisits c x w).reverse ++ (halfVisits c y v).tail

theorem directRoute_length (c : K) (x y : Option K) (w v : List Bool) :
    (directRoute c x y w v).length = w.length + v.length + 1 := by
  simp only [directRoute, List.length_append, List.length_reverse, halfVisits_length,
    halfVisits_tail, List.length_ofFn]
  omega

theorem directRoute_spec [DecidableEq K] (c : K) (x y : Option K) (w v : List Bool)
    (h : directWalk c w x = directWalk c v y) :
    (directRoute c x y w v).head? = some x ∧ (directRoute c x y w v).getLast? = some y ∧
    (directRoute c x y w v).Chain' (DirectAdjacent c) ∧
    (directRoute c x y w v).toFinset = (halfVisits c x w).toFinset ∪ (halfVisits c y v).toFinset := by
  let z := directWalk c w x
  let xs := (halfVisits c x w).tail.reverse
  let ys := (halfVisits c y v).tail
  have shape (a : Option K) (w : List Bool) :
      halfVisits c a w = directWalk c w a :: (halfVisits c a w).tail := by
    cases w <;> simp only [halfVisits_nil, halfVisits_cons, List.tail_cons]
    rfl
  have hx : (halfVisits c x w).reverse = xs ++ [z] := by
    rw [shape x w, List.reverse_cons]
  have hy : halfVisits c y v = z :: ys := by
    rw [shape y v]
    congr 1
    exact h.symm
  have hxlast : (xs ++ [z]).head? = some x := by
    rw [← hx, List.head?_reverse, halfVisits_last]
  have hxchain : (xs ++ [z]).Chain' (DirectAdjacent c) := by
    rw [← hx, List.chain'_reverse]
    exact (halfVisits_chain c x w).imp (fun _ _ ⟨b, h⟩ => ⟨b, h.symm⟩)
  have hychain : (z :: ys).Chain' (DirectAdjacent c) := hy ▸ halfVisits_chain c y v
  rw [directRoute, hx]
  refine ⟨List.head?_append hxlast, ?_, ?_, ?_⟩
  · rw [List.append_assoc]
    apply List.getLast?_append
    change (z :: ys).getLast? = some y
    rw [← hy]
    exact halfVisits_last c y v
  · exact hxchain.append_overlap hychain (by simp)
  · have hxset : (xs ++ [z]).toFinset = (halfVisits c x w).toFinset := by
      rw [← hx, List.toFinset_reverse]
    rw [← hxset, hy]
    ext a
    simp only [List.toFinset_append, List.toFinset_cons, List.toFinset_nil,
      Finset.mem_union, Finset.mem_insert, Finset.not_mem_empty, or_false]
    tauto

theorem halfVisits_load [DecidableEq K] [Fintype K] {c : K} (hc : c ≠ 0)
    (z : Option K) (w : List Bool) :
    (univ.filter fun x => z ∈ (halfVisits c x w).toFinset).card ≤ w.length + 1 := by
  induction w with
  | nil =>
    have eq : (univ.filter fun x => z ∈ (halfVisits c x []).toFinset) = {z} := by
      ext x
      simp [eq_comm]
    rw [eq]
    simp
  | cons b w ih =>
    have bij := walk_bijective hc (invertLetters (b :: w))
    obtain ⟨start, hstart⟩ := bij.surjective z
    have h : (univ.filter fun x => z ∈ (halfVisits c x (b :: w)).toFinset) ⊆
        insert start (univ.filter fun x => z ∈ (halfVisits c x w).toFinset) := by
      intro x hx
      have hz := (mem_filter.mp hx).2
      rw [halfVisits_cons, List.toFinset_cons, mem_insert] at hz
      obtain hz | hz := hz
      · exact mem_insert.mpr (Or.inl (bij.injective (hz.symm.trans hstart.symm)))
      · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _, hz⟩)
    exact (card_le_card h).trans ((card_insert_le _ _).trans (Nat.add_le_add_right ih 1))

end Andreev.Paper

#print axioms Andreev.Paper.halfVisits_load
#print axioms Andreev.Paper.directRoute_spec
#print axioms Andreev.Paper.directRoute_length
