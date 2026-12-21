import TreeGrow

namespace Andreev.Bit

open Andreev.Network Andreev.Routing

variable {A X : Type} [DecidableEq A] {s t : A → X} {F S : Finset A}

private theorem vertex_mono {x : X} (sub : S ⊆ F) :
    AtVertex s t S x → AtVertex s t F x := by
  rintro ⟨a, ha, hx⟩
  exact ⟨a, sub ha, hx⟩

private theorem left_vertex {a : A} (ha : a ∈ S) : AtVertex s t S (s a) :=
  ⟨a, ha, Or.inl rfl⟩

private theorem right_vertex {a : A} (ha : a ∈ S) : AtVertex s t S (t a) :=
  ⟨a, ha, Or.inr rfl⟩

private theorem leaf_fresh {a : A} (leaf : NewLeaf s t F S a) : a ∉ S :=
  fun ha => leaf.2 ⟨fun _ => right_vertex ha, fun _ => left_vertex ha⟩

private theorem singleton_tree (s t : A → X) (b : A) (ne : s b ≠ t b) :
    CutTree s t {b} := by
  constructor
  · intro P respects x y hx hy px
    obtain ⟨i, hi, hx⟩ := hx
    obtain ⟨j, hj, hy⟩ := hy
    simp only [Finset.mem_singleton] at hi hj
    subst i
    subst j
    have same := respects b (Finset.mem_singleton_self b)
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact px
    · exact same.mp px
    · exact same.mpr px
    · exact px
  · intro e he
    have eq := Finset.mem_singleton.mp he
    subst e
    refine ⟨(· = s b), fun h => ne (h.mp rfl).symm, ?_⟩
    intro a ha different
    exact (different (Finset.mem_singleton.mp ha)).elim

private theorem insert_tree {a : A} (tree : CutTree s t S)
    (leaf : NewLeaf s t F S a) : CutTree s t (insert a S) := by
  classical
  have ends : ∃ u v, AtVertex s t S u ∧ ¬ AtVertex s t S v ∧
      ((s a = u ∧ t a = v) ∨ (s a = v ∧ t a = u)) := by
    by_cases hs : AtVertex s t S (s a) <;> by_cases ht : AtVertex s t S (t a)
    · exact (leaf.2 ⟨fun _ => ht, fun _ => hs⟩).elim
    · exact ⟨s a, t a, hs, ht, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨t a, s a, ht, hs, Or.inr ⟨rfl, rfl⟩⟩
    · exact (leaf.2 ⟨fun h => (hs h).elim, fun h => (ht h).elim⟩).elim
  obtain ⟨u, v, hu, hv, orientation⟩ := ends
  have transfer (P : X → Prop) :
      (P (s a) ↔ P (t a)) ↔ (P u ↔ P v) := by
    rcases orientation with ⟨hs, ht⟩ | ⟨hs, ht⟩
    · rw [hs, ht]
    · rw [hs, ht]
      exact ⟨Iff.symm, Iff.symm⟩
  have vertices {x : X} (hx : AtVertex s t (insert a S) x) :
      AtVertex s t S x ∨ x = v := by
    obtain ⟨i, hi, hx⟩ := hx
    rcases Finset.mem_insert.mp hi with rfl | hi
    · rcases orientation with ⟨hs, ht⟩ | ⟨hs, ht⟩
      · rw [hs, ht] at hx
        rcases hx with rfl | rfl
        · exact Or.inl hu
        · exact Or.inr rfl
      · rw [hs, ht] at hx
        rcases hx with rfl | rfl
        · exact Or.inr rfl
        · exact Or.inl hu
    · exact Or.inl ⟨i, hi, hx⟩
  constructor
  · intro P respects x y hx hy px
    have anchor (z : X) (hz : AtVertex s t (insert a S) z) : P z ↔ P u := by
      rcases vertices hz with hz | rfl
      · have old (i : A) (hi : i ∈ S) := respects i (Finset.mem_insert_of_mem hi)
        exact ⟨tree.1 P old z u hz hu, tree.1 P old u z hu hz⟩
      · exact ((transfer P).mp (respects a (Finset.mem_insert_self a S))).symm
    exact (anchor y hy).mpr ((anchor x hx).mp px)
  · intro e he
    rcases Finset.mem_insert.mp he with rfl | he
    · refine ⟨(· = v), fun h => hv (((transfer (· = v)).mp h).mpr rfl ▸ hu), ?_⟩
      intro i hi different
      have old : i ∈ S := (Finset.mem_insert.mp hi).resolve_left different
      exact ⟨fun h => (hv (h ▸ left_vertex old)).elim,
        fun h => (hv (h ▸ right_vertex old)).elim⟩
    · obtain ⟨P, separates, respects⟩ := tree.2 e he
      let Q (x : X) := if x = v then P u else P x
      have unchanged {x : X} (hx : AtVertex s t S x) : Q x = P x := by
        have distinct : x ≠ v := fun eq => hv (eq ▸ hx)
        exact if_neg distinct
      refine ⟨Q, ?_, ?_⟩
      · rw [unchanged (left_vertex he), unchanged (right_vertex he)]
        exact separates
      · intro i hi different
        rcases Finset.mem_insert.mp hi with rfl | hi
        · apply (transfer Q).mpr
          rw [unchanged hu]
          simp [Q]
        · rw [unchanged (left_vertex hi), unchanged (right_vertex hi)]
          exact respects i hi different

private theorem spans_of_closed (sub : S ⊆ F) (nonempty : S.Nonempty)
    (linked : Linked s t F) (closed : ¬ ∃ a, NewLeaf s t F S a) :
    ∀ x, AtVertex s t S x ↔ AtVertex s t F x := by
  classical
  intro x
  refine ⟨vertex_mono sub, fun hx => ?_⟩
  obtain ⟨b, hb⟩ := nonempty
  apply linked (AtVertex s t S) ?_ (s b) x (vertex_mono sub (left_vertex hb)) hx
    (left_vertex hb)
  intro a ha
  by_contra crossing
  exact closed ⟨a, ha, crossing⟩

/-- After one step per available edge index, the planted tree spans the input vertices. -/
theorem plant_correct {A X : Type} [Fintype A] [DecidableEq A] (ord : Numbering A)
    (s t : A → X) (F : Finset A) (b : A) (hb : b ∈ F) (ne : ∀ a, s a ≠ t a)
    (linked : Linked s t F) :
    let S := plant ord s t F b (Fintype.card A)
    S ⊆ F ∧ S.Nonempty ∧ CutTree s t S ∧ ∀ x, AtVertex s t S x ↔ AtVertex s t F x := by
  classical
  let state := plant ord s t F b
  have invariant (j : ℕ) :
      state j ⊆ F ∧ (state j).Nonempty ∧ CutTree s t (state j) ∧
      ((∃ a, NewLeaf s t F (state j) a) → j ≤ (state j).card) := by
    induction j with
    | zero =>
      exact ⟨Finset.singleton_subset_iff.mpr hb, ⟨b, Finset.mem_singleton_self b⟩,
        singleton_tree s t b (ne b), fun _ => Nat.zero_le _⟩
    | succ j ih =>
      obtain ⟨sub, nonempty, tree, count⟩ := ih
      change plantStep ord s t F (state j) ⊆ F ∧
        (plantStep ord s t F (state j)).Nonempty ∧
        CutTree s t (plantStep ord s t F (state j)) ∧
        ((∃ a, NewLeaf s t F (plantStep ord s t F (state j)) a) →
          j + 1 ≤ (plantStep ord s t F (state j)).card)
      unfold plantStep
      by_cases hit : ∃ a, NewLeaf s t F (state j) a
      · rw [dif_pos hit]
        let a := ord.first (NewLeaf s t F (state j)) hit
        have leaf : NewLeaf s t F (state j) a := ord.first_spec _ hit
        refine ⟨Finset.insert_subset_iff.mpr ⟨leaf.1, sub⟩, ⟨a, Finset.mem_insert_self a _⟩,
          insert_tree tree leaf, fun _ => ?_⟩
        change j + 1 ≤ (insert a (state j)).card
        rw [Finset.card_insert_of_not_mem (leaf_fresh leaf)]
        exact Nat.succ_le_succ (count hit)
      · rw [dif_neg hit]
        exact ⟨sub, nonempty, tree, fun impossible => (hit impossible).elim⟩
  let n := Fintype.card A
  obtain ⟨sub, nonempty, tree, count⟩ := invariant n
  have closed : ¬ ∃ a, NewLeaf s t F (state n) a := by
    intro hit
    have lower := count hit
    obtain ⟨a, leaf⟩ := hit
    have strict : state n ⊂ (Finset.univ : Finset A) :=
      (Finset.ssubset_iff_of_subset (Finset.subset_univ _)).mpr
        ⟨a, Finset.mem_univ _, leaf_fresh leaf⟩
    have upper : (state n).card < n := by
      simpa [n] using Finset.card_lt_card strict
    exact (not_lt_of_ge lower) upper
  exact ⟨sub, nonempty, tree, spans_of_closed sub nonempty linked closed⟩

end Andreev.Bit

#print axioms Andreev.Bit.plant_correct
