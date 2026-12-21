import CompareGraph
import Mathlib.Logic.Equiv.Fin

namespace Andreev.Marked

def lo {r : ℕ} (i : Fin r) : Fin (2 * r) :=
  ⟨i.val, by have := i.isLt; omega⟩

def hi {r : ℕ} (i : Fin r) : Fin (2 * r) :=
  ⟨r + i.val, by have := i.isLt; omega⟩

@[simp] theorem lo_val {r : ℕ} (i : Fin r) : (lo i).val = i.val := rfl
@[simp] theorem hi_val {r : ℕ} (i : Fin r) : (hi i).val = r + i.val := rfl

theorem lo_injective {r : ℕ} : Function.Injective (@lo r) :=
  fun _ _ h => Fin.ext (congrArg (fun x : Fin (2 * r) => x.val) h)

theorem hi_injective {r : ℕ} : Function.Injective (@hi r) :=
  fun _ _ h => Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))

theorem lo_ne_hi {r : ℕ} (i j : Fin r) : lo i ≠ hi j := by
  intro h
  have he : i.val = r + j.val := congrArg Fin.val h
  have := i.isLt
  omega

theorem lo_or_hi {r : ℕ} (x : Fin (2 * r)) :
    (∃ i : Fin r, lo i = x) ∨ ∃ i : Fin r, hi i = x := by
  by_cases hx : x.val < r
  · exact Or.inl ⟨⟨x.val, hx⟩, Fin.ext rfl⟩
  · exact Or.inr ⟨⟨x.val - r, by omega⟩, Fin.ext (by change r + (x.val - r) = x.val; omega)⟩

@[simp] theorem finRotate_step {n : ℕ} (i : Fin n) (h : i.val + 1 < n) :
    finRotate n i = ⟨i.val + 1, h⟩ := by
  cases n with
  | zero => omega
  | succ n =>
    rcases i with ⟨k, hk⟩
    change k + 1 < n + 1 at h
    exact finRotate_of_lt (by omega)

private theorem rotate_ne_self {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    i ≠ finRotate n i := by
  cases n with
  | zero => omega
  | succ n =>
    intro he
    by_cases h : i.val + 1 < n + 1
    · rw [finRotate_step i h] at he
      have hv : i.val = i.val + 1 := congrArg Fin.val he
      omega
    · have hlast : i = Fin.last n := Fin.ext (by
        have := i.isLt
        change i.val = n
        omega)
      rw [hlast, finRotate_last] at he
      have hv : n = 0 := congrArg Fin.val he
      omega

/-- The oriented edge IDs distinguish the cycle and the permutation matching. -/
def cycleGraph {r : ℕ} (hr : 0 < r) (σ : Equiv.Perm (Fin r)) :
    Network.Graph (Fin (2 * r)) (Fin (2 * r) ⊕ Fin r) Empty where
  src := Sum.elim id lo
  dst := Sum.elim (finRotate (2 * r)) (hi ∘ σ)
  anchor := .inl ⟨0, by omega⟩
  tests := fun _ _ => True
  data := Function.Embedding.ofIsEmpty
  loopless
    | .inl i => rotate_ne_self (by omega) i
    | .inr j => lo_ne_hi j (σ j)
  connected := by
    have reach (k : ℕ) (hk : k < 2 * r) :
        Relation.ReflTransGen
          (DG285.Sign.Adjacent (Sum.elim id lo) (Sum.elim (finRotate (2 * r)) (hi ∘ σ)))
          ⟨0, by omega⟩ ⟨k, hk⟩ := by
      induction k with
      | zero => exact Relation.ReflTransGen.refl
      | succ k ih =>
        have hk' : k < 2 * r := by omega
        exact (ih hk').tail
          ⟨Sum.inl ⟨k, hk'⟩, Or.inl ⟨rfl, finRotate_step ⟨k, hk'⟩ hk⟩⟩
    exact fun v => reach v.val v.isLt
  away := fun i => nomatch i
  free := fun i => nomatch i

variable {r : ℕ} (hr : 0 < r) (σ : Equiv.Perm (Fin r))

@[simp] theorem cycleGraph_src_inl (i : Fin (2 * r)) :
    (cycleGraph hr σ).src (.inl i) = i := rfl

@[simp] theorem cycleGraph_dst_inl (i : Fin (2 * r)) :
    (cycleGraph hr σ).dst (.inl i) = finRotate (2 * r) i := rfl

@[simp] theorem cycleGraph_src_inr (j : Fin r) :
    (cycleGraph hr σ).src (.inr j) = lo j := rfl

@[simp] theorem cycleGraph_dst_inr (j : Fin r) :
    (cycleGraph hr σ).dst (.inr j) = hi (σ j) := rfl

end Andreev.Marked

#print axioms Andreev.Marked.lo_injective
#print axioms Andreev.Marked.hi_injective
#print axioms Andreev.Marked.lo_ne_hi
#print axioms Andreev.Marked.lo_or_hi
#print axioms Andreev.Marked.finRotate_step
#print axioms Andreev.Marked.cycleGraph
