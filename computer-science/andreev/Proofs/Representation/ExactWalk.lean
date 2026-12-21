import Trails
import Mathlib.Data.List.Chain

namespace Andreev.ExactRoute

open Andreev.Word

variable {K : Type} [Field K] [DecidableEq K]

/-- An edge of the word graph, allowed in either direction. -/
def Adjacent (c : K) (x y : Option K) : Prop :=
  ∃ b, step c b x = y ∨ step c b y = x

private theorem adjacent_symm {c : K} {x y : Option K} :
    Adjacent c x y → Adjacent c y x :=
  fun ⟨b, h⟩ => ⟨b, h.symm⟩

/-- After the full word's image, record the images of its proper suffixes. -/
private noncomputable def suffixVisits (c : K) (x : Option K) :
    List Bool → List (Option K)
  | [] => []
  | _ :: w => walk c w x :: suffixVisits c x w

private theorem suffixVisits_spec (c : K) (x : Option K) (w : List Bool) :
    let visits := walk c w x :: suffixVisits c x w
    visits.getLast? = some x ∧ visits.Chain' (Adjacent c) ∧
      visits.toFinset = trail c x w ∧ (suffixVisits c x w).length = w.length := by
  induction w with
  | nil =>
    change ([x] : List (Option K)).getLast? = some x ∧
      [x].Chain' (Adjacent c) ∧ [x].toFinset = trail c x [] ∧ 0 = 0
    simp [trail]
  | cons b w ih =>
    obtain ⟨hl, hc, hs, hn⟩ := ih
    change (step c b (walk c w x) :: walk c w x :: suffixVisits c x w).getLast? = some x ∧
      (step c b (walk c w x) :: walk c w x :: suffixVisits c x w).Chain' (Adjacent c) ∧
      (step c b (walk c w x) :: walk c w x :: suffixVisits c x w).toFinset =
        insert (step c b (walk c w x)) (trail c x w) ∧
      (walk c w x :: suffixVisits c x w).length = (b :: w).length
    exact ⟨by simpa using hl, hc.cons ⟨b, Or.inr rfl⟩, by simp only [List.toFinset_cons, hs],
      by simp only [List.length_cons, hn]⟩

/-- Follow the first word and reverse the second, counting the common image once. -/
theorem exists_walk_of_meeting (c : K) (x y : Option K) (w v : List Bool)
    (h : walk c w x = walk c v y) :
    ∃ visits : List (Option K), visits.head? = some x ∧ visits.getLast? = some y ∧
      visits.Chain' (Adjacent c) ∧ visits.toFinset = trail c x w ∪ trail c y v ∧
      visits.length = w.length + v.length + 1 := by
  obtain ⟨hxl, hxc, hxs, hxn⟩ := suffixVisits_spec c x w
  obtain ⟨hyl, hyc, hys, hyn⟩ := suffixVisits_spec c y v
  let z := walk c w x
  let xs := (suffixVisits c x w).reverse
  let ys := suffixVisits c y v
  change (z :: suffixVisits c x w).getLast? = some x at hxl
  change (z :: suffixVisits c x w).Chain' (Adjacent c) at hxc
  change (z :: suffixVisits c x w).toFinset = trail c x w at hxs
  have hxrev : (z :: suffixVisits c x w).reverse = xs ++ [z] := List.reverse_cons _ _
  have hy : z :: ys = walk c v y :: suffixVisits c y v := by rw [show z = walk c v y from h]
  have hhead : (xs ++ [z]).head? = some x := by rw [← hxrev, List.head?_reverse, hxl]
  have hxchain : (xs ++ [z]).Chain' (Adjacent c) := by
    rw [← hxrev, List.chain'_reverse]
    exact hxc.imp fun _ _ hab => adjacent_symm hab
  refine ⟨(xs ++ [z]) ++ ys, ?_, ?_, ?_, ?_, ?_⟩
  · exact List.head?_append hhead
  · rw [List.append_assoc]
    apply List.getLast?_append
    change (z :: ys).getLast? = some y
    rw [hy]
    exact hyl
  · exact hxchain.append_overlap (by simpa only [List.singleton_append, hy] using hyc)
      (by simp)
  · have hxset : (xs ++ [z]).toFinset = trail c x w := by
      rw [← hxrev, List.toFinset_reverse, hxs]
    have hyset : (z :: ys).toFinset = trail c y v := by rw [hy, hys]
    rw [← hxset, ← hyset]
    ext a
    simp only [List.toFinset_append, List.toFinset_cons, List.toFinset_nil,
      Finset.mem_union, Finset.mem_insert, Finset.not_mem_empty, or_false]
    tauto
  · simp only [List.length_append, List.length_singleton, xs, ys, List.length_reverse, hxn, hyn]
    omega

/-- A list of n + 1 visits has n edges, including any repeated visits. -/
theorem exists_bounded_walk_of_meeting (c : K) (x y : Option K) (w v : List Bool)
    (h : walk c w x = walk c v y) {L : ℕ} (hw : w.length ≤ L) (hv : v.length ≤ L) :
    ∃ visits : List (Option K), visits.head? = some x ∧ visits.getLast? = some y ∧
      visits.Chain' (Adjacent c) ∧ visits.toFinset = trail c x w ∪ trail c y v ∧
      visits.length - 1 ≤ 2 * L := by
  obtain ⟨visits, hx, hy, hc, hs, hn⟩ := exists_walk_of_meeting c x y w v h
  exact ⟨visits, hx, hy, hc, hs, by omega⟩

#print axioms Andreev.ExactRoute.exists_walk_of_meeting
#print axioms Andreev.ExactRoute.exists_bounded_walk_of_meeting

end Andreev.ExactRoute
