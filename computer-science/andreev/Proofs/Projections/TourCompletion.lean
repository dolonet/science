import TourCard
import FirstDivergence
import FreeTargets
import RestrictOrder

namespace Andreev.Cuts

open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] {root : V}

abbrev Completions (I : Finset V) (t : Tours root) :=
  {u : Tours root // ∀ x, x ∉ I → u.val x = t.val x}

private theorem next_step (u : Tours root) (a : V)
    (j i : Fin (Fintype.card V)) (eq : i.val = j.val + 1) :
    (journey u a).val i = u.val ((journey u a).val j) := by
  rw [journey_at,journey_at,eq,Function.iterate_succ_apply']

theorem first_targets (I : Finset V) (t : Tours root) (u v : Completions I t) (a : V)
    (i : Fin (Fintype.card V))
    (early : ∀ j, j < i → (journey u.val a).val j = (journey v.val a).val j)
    (diff : (journey u.val a).val i ≠ (journey v.val a).val i) :
    (journey u.val a).val i ∈ I.map t.val.toEmbedding ∧
      (journey v.val a).val i ∈ I.map t.val.toEmbedding := by
  have pos : 0 < i.val := by
    by_contra! h
    have z : i.val = 0 := by omega
    exact diff (((journey u.val a).property i z).trans ((journey v.val a).property i z).symm)
  let j : Fin (Fintype.card V) := ⟨i.val-1, by omega⟩
  have eq : i.val = j.val + 1 := by dsimp [j]; omega
  have prev := early j (by change j.val < i.val; omega)
  rw [next_step _ _ j i eq, next_step v.val _ j i eq, prev] at diff ⊢
  let x := (journey v.val a).val j
  have mem : x ∈ I := by
    by_contra hx
    exact diff ((u.property x hx).trans (v.property x hx).symm)
  exact ⟨target_mem I _ _ u.property x mem, target_mem I _ _ v.property x mem⟩

/-- Completing all outgoing arcs except those of I takes at most (|I|-1)!
choices. Start at one free target and record their order of appearance. -/
theorem completion_bound (I : Finset V) (t : Tours root) (hi : 0 < I.card) :
    Fintype.card (Completions I t) ≤ (I.card - 1).factorial := by
  let S := I.map t.val.toEmbedding
  have card : S.card = I.card := Finset.card_map _
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
  let a : S := ⟨x,hx⟩
  choose f h using fun u : Completions I t => restrict_order S a (journey u.val a.val)
  have inj : Function.Injective f := by
    intro u v eq
    apply Subtype.ext
    apply journey_inj root a.val
    apply Subtype.ext
    apply unique_order S _ _ _ (first_targets I t u v a.val)
    intro r s
    rw [← h u r s, ← h v r s, eq]
  have count := Fintype.card_le_of_injective f inj
  rwa [orders_card,Fintype.card_coe,card] at count

#print axioms first_targets
#print axioms completion_bound

end Andreev.Cuts
