import Grid.SuccinctCostRaw

/-!
# Implementation choices in the scan model

The denotation of a finite enumeration in Lean uses toList. Both the
Boolean and its operation count agree with a scan of the original
duplicate-free input in any order. No sorting or ordering oracle is
required. Signed integer coordinate tests on input cells only need two
extra bits for the difference and the translated coordinate.
-/

namespace Grid.SuccinctCost.Test
open Finset
variable {α : Type} {B d : ℕ}

theorem scan_perm (f : α → Bool × ℕ) {l r : List α} (e : l.Perm r) :
    scan f l = scan f r := by
  induction e with
  | nil => rfl
  | cons a _ ih => simp only [scan,ih]
  | trans _ _ i j => exact i.trans j
  | swap x y l =>
    simp only [scan,Prod.mk.injEq]
    exact ⟨Bool.and_left_comm ..,by omega⟩

theorem order_independent [Fintype α] {P : α → Prop} (h : Fintype.card α ≤ B)
    (l : List α) (nd : l.Nodup) (hl : l.length ≤ B) (cover : ∀ a, a ∈ l)
    (f : ∀ a, Test B d (P a)) :
    all h f = allList l hl cover f := by
  have e : (univ : Finset α).toList.Perm l :=
    (List.perm_ext_iff_of_nodup (nodup_toList _) nd).mpr (by simp [cover])
  have eq := scan_perm (fun a => ((f a).value,(f a).steps)) e
  simp only [all,allList,Test.mk.injEq]
  exact ⟨congrArg Prod.fst eq,congrArg Prod.snd eq⟩

theorem coordinate_size {w : ℕ} {a x y : ℤ}
    (ha : |a| < 2^w) (hx : |x| < 2^w) (hy : |y| < 2^w) :
    |x-y| < 2^(w+1) ∧ |a+(x-y)| < 2^(w+2) := by
  rw [pow_succ _ w,pow_succ _ (w+1),pow_succ]
  rw [abs_lt] at ha hx hy
  rw [abs_lt,abs_lt]
  omega

end Grid.SuccinctCost.Test
