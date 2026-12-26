import Grid.FiniteLowerInvoke
import Grid.FiniteLowerTree
import Grid.FiniteLowerStackOps

/-! Address assignment for calls. The input and result can use any two
earlier distinct tracks. The scratch interval starts at a fixed offset. -/
namespace Grid.FiniteLower
open FiniteProgram

abbrev single {k : ℕ} (i : Fin k) (v : List Symbol) : Memory k :=
  Memory.write (fun _ => []) i v

def sites {n : ℕ} (k base : ℕ) (src dest : Fin n) (hs : src.val < base) (hd : dest.val < base)
    (hp : base+k ≤ n) (hne : src ≠ dest) : Fin (k+2) ↪ Fin n where
  toFun := Fin.cases src (Fin.cases dest (fun j : Fin k => ⟨base+j.val,by have := j.isLt; omega⟩))
  inj' := by
    intro i j h
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => rfl
      | succ j =>
        cases j using Fin.cases with
        | zero => exact False.elim (hne h)
        | succ j => have e := congrArg Fin.val h; change src.val = base+j.val at e; omega
    | succ i =>
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => exact False.elim (hne h.symm)
        | succ j =>
          cases j using Fin.cases with
          | zero => rfl
          | succ j => have e := congrArg Fin.val h; change dest.val = base+j.val at e; omega
      | succ i =>
        cases j using Fin.cases with
        | zero => have e := congrArg Fin.val h; change base+i.val = src.val at e; omega
        | succ j =>
          cases j using Fin.cases with
          | zero => have e := congrArg Fin.val h; change base+i.val = dest.val at e; omega
          | succ j =>
            have e := congrArg Fin.val h
            change base+i.val = base+j.val at e
            have he : i = j := Fin.ext (by omega)
            subst j
            rfl

@[simp] theorem sites_zero {n k base : ℕ} {src dest : Fin n} {hs hd hp hne} :
    (sites k base src dest hs hd hp hne) 0 = src := rfl

@[simp] theorem sites_one {n k base : ℕ} {src dest : Fin n} {hs hd hp hne} :
    (sites k base src dest hs hd hp hne) 1 = dest := rfl

theorem sites_rest {n k base : ℕ} {src dest : Fin n} {hs hd hp hne}
    {j : Fin (k+2)} (h₀ : j ≠ 0) (h₁ : j ≠ 1) :
    base ≤ ((sites k base src dest hs hd hp hne) j).val := by
  cases j using Fin.cases with
  | zero => exact False.elim (h₀ rfl)
  | succ j =>
    cases j using Fin.cases with
    | zero => exact False.elim (h₁ rfl)
    | succ j => exact Nat.le_add_right _ _

end Grid.FiniteLower
