import Specialize

open scoped BigOperators

namespace DG29

/-- A word has even parity when the number of its true coordinates is even. -/
def evenWord {I : Type} [Fintype I] (x : I → Bool) : Prop :=
  (Finset.univ.filter (fun i => x i = true)).card % 2 = 0

theorem even_flip {I : Type} [Fintype I] [DecidableEq I] {x : I → Bool}
    (h : evenWord x) (i : I) : ¬ evenWord (Function.update x i (!(x i))) := by
  let support := Finset.univ.filter (fun j => x j = true)
  let changed := Finset.univ.filter (fun j => Function.update x i (!(x i)) j = true)
  change support.card % 2 = 0 at h
  change ¬ changed.card % 2 = 0
  cases hx : x i with
  | false =>
    have hi : i ∉ support := by simp [support, hx]
    have hset : changed = insert i support := by
      ext j
      by_cases hj : j = i
      · subst j
        simp [changed, hx]
      · simp [changed, support, hj, Function.update_noteq]
    rw [hset, Finset.card_insert_of_not_mem hi]
    omega
  | true =>
    have hi : i ∈ support := by simp [support, hx]
    have hset : changed = support.erase i := by
      ext j
      by_cases hj : j = i
      · subst j
        simp [changed, hx]
      · simp [changed, support, hj, Function.update_noteq]
    rw [hset]
    have hcard := Finset.card_erase_add_one hi
    omega

/-- Append the parity of the free coordinates and put zeros on the prefix. -/
theorem even_cube (l m : ℕ) :
    ∃ z : (Fin m → Bool) ↪ ((Fin l ⊕ Fin (m + 1)) → Bool),
      ∀ a, evenWord (z a) ∧ ∀ i, z a (.inl i) = false := by
  let weight (a : Fin m → Bool) := (Finset.univ.filter (fun j => a j = true)).card
  let parity (a : Fin m → Bool) := decide (weight a % 2 = 1)
  let z : (Fin m → Bool) ↪ ((Fin l ⊕ Fin (m + 1)) → Bool) :=
    { toFun := fun a => Sum.elim (fun _ => false) (Fin.lastCases (parity a) a)
      inj' := by
        intro a b hab
        funext i
        simpa only [Sum.elim_inr, Fin.lastCases_castSucc] using
          congrFun hab (Sum.inr i.castSucc) }
  refine ⟨z, fun a => ⟨?_, fun _ => rfl⟩⟩
  have count : (Finset.univ.filter (fun i => z a i = true)).card =
      weight a + (if weight a % 2 = 1 then 1 else 0) := by
    have hsum : (∑ i : Fin l ⊕ Fin (m + 1), if z a i = true then 1 else 0) =
        (Finset.univ.filter (fun i => z a i = true)).card :=
      Finset.sum_boole (α := ℕ) (fun i => z a i = true) Finset.univ
    rw [← hsum, Fintype.sum_sum_type, Fin.sum_univ_castSucc]
    change (∑ _i : Fin l, if false = true then 1 else 0) +
      ((∑ i : Fin m, if Fin.lastCases (parity a) a i.castSucc = true then 1 else 0) +
        (if Fin.lastCases (parity a) a (Fin.last m) = true then 1 else 0)) = _
    simp only [Bool.false_eq_true, if_false, Finset.sum_const_zero, zero_add,
      Fin.lastCases_castSucc, Fin.lastCases_last, parity, decide_eq_true_eq]
    have hsumA : (∑ i : Fin m, if a i = true then 1 else 0) = weight a :=
      Finset.sum_boole (α := ℕ) (fun i => a i = true) Finset.univ
    rw [hsumA]
  change (Finset.univ.filter (fun i => z a i = true)).card % 2 = 0
  rw [count]
  split <;> omega

#print axioms even_flip
#print axioms even_cube

end DG29
