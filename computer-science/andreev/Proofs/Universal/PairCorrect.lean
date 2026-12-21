import PairState

namespace Andreev.Two

open Andreev.Bit

variable {F K V : Type} [Field F] [Field K] [Fintype F] [Fintype K] [Algebra F K]
  [DecidableEq K] [Fintype V] (q : SquareField F K) (r : V → Reflection F) (e : Numbering V)
  (k : Numbering K)

private theorem SquareField.pair_prefix
    (room : 2 * Fintype.card V + 2 ≤ Fintype.card F) (n : ℕ) (hn : n ≤ e.size) :
    let t := q.pairState r e k room n
    (∀ a, (e.rank a).val < n → t a ∈ q.pool (r a)) ∧
    (∀ a b, (e.rank a).val < (e.rank b).val → (e.rank b).val < n →
      t b ≠ t a ∧ t b ≠ q.σ (t a)) := by
  induction n with
  | zero =>
    exact ⟨fun _ h => (Nat.not_lt_zero _ h).elim, fun _ _ _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ n ih =>
    have hj : n < e.size := hn
    obtain ⟨mem, fresh⟩ := ih hj.le
    let j : Fin e.size := ⟨n, hj⟩
    let t := q.pairState r e k room n
    have chosen : q.available r e j t (q.nextPoint r e k room j t) :=
      k.first_spec _ _
    have keep (a : V) (ha : (e.rank a).val < n) :
        q.pairState r e k room (n + 1) a = t a := by
      simp only [SquareField.pairState, dif_pos hj, if_neg ha.ne, t]
    have write (a : V) (ha : (e.rank a).val = n) :
        q.pairState r e k room (n + 1) a = q.nextPoint r e k room j t := by
      simp only [SquareField.pairState, dif_pos hj, if_pos ha, j, t]
    refine ⟨?_, ?_⟩
    · intro a ha
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ ha) with old | new
      · rw [keep a old]
        exact mem a old
      · have idx : e.rank a = j := Fin.ext new
        have elem : e.elem j = a := by
          rw [← idx, Numbering.rank, e.elem.apply_symm_apply]
        rw [write a new, ← elem]
        exact chosen.1
    · intro a b hab hb
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hb) with old | new
      · rw [keep a (hab.trans old), keep b old]
        exact fresh a b hab old
      · have ha : (e.rank a).val < n := new ▸ hab
        rw [keep a ha, write b new]
        exact chosen.2 a ha

theorem SquareField.pair_correct (room : 2 * Fintype.card V + 2 ≤ Fintype.card F) :
    let t := q.pairState r e k room e.size
    (∀ a, t a ∈ q.pool (r a)) ∧
    Function.Injective (fun p : V × Bool => if p.2 then q.σ (t p.1) else t p.1) := by
  obtain ⟨mem, fresh⟩ := q.pair_prefix r e k room e.size le_rfl
  have hm a := mem a (e.rank a).isLt
  exact ⟨hm, q.ordered_distinct e _ (fun a => (q.partner (r a) (hm a)).2)
    (fun a b hab => fresh a b hab (e.rank b).isLt)⟩

#print axioms Andreev.Two.SquareField.pair_correct

end Andreev.Two
