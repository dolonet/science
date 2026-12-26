import Grid.FixedGreedyCatalogue

/-! Serialization of the two colour masks and ordered-pair block. -/
namespace Grid.FixedGreedy
open BudgetVerify Verifier.Loop
variable {n r : ℕ}

def pack (w : Slot n → Bool) :=
  List.ofFn fun i : Fin (stride n) => w ((slotIndex n).symm i)

theorem split_records (f : Fin r → Slot n → Bool) :
    printEvidence f = (List.ofFn fun i => pack (f i)).join := by
  rw [printEvidence,List.ofFn_mul]
  apply congrArg List.join
  apply congrArg List.ofFn
  funext i
  unfold pack
  apply congrArg List.ofFn
  funext j
  have he (h : i.val*stride n+j.val < r*stride n) :
      (address n r).symm ⟨i.val*stride n+j.val,h⟩ = (i,(slotIndex n).symm j) := by
    apply (address n r).symm_apply_eq.mpr
    apply Fin.ext
    change i.val*stride n+j.val = (slotIndex n ((slotIndex n).symm j)).val+stride n*i.val
    rw [Equiv.apply_symm_apply,Nat.add_comm,Nat.mul_comm]
  dsimp only
  rw [he]

theorem single (w : Slot n → Bool) :
    printEvidence (fun _ : Fin 1 => w) = pack w := by
  rw [split_records,List.ofFn_succ,List.ofFn_zero]
  simp

theorem pack_eq (w : Slot n → Bool) :
    pack w = List.ofFn (fun i => w (.inl i)) ++
      (List.ofFn (fun i => w (.inr (.inl i))) ++
        (List.ofFn (fun i => List.ofFn fun j => w (.inr (.inr (i,j))))).join) := by
  have he : stride n = n+(n+n*n) := by unfold stride; omega
  rw [pack,List.ofFn_congr he,List.ofFn_add,List.ofFn_add,List.ofFn_mul]
  refine congrArg₂ List.append ?_ (congrArg₂ List.append ?_ ?_)
  · apply congrArg List.ofFn; funext i
    apply congrArg w
    exact (slotIndex n).symm_apply_eq.mpr rfl
  · apply congrArg List.ofFn; funext i
    apply congrArg w
    exact (slotIndex n).symm_apply_eq.mpr rfl
  · apply congrArg List.join; apply congrArg List.ofFn; funext i
    apply congrArg List.ofFn; funext j
    apply congrArg w
    apply (slotIndex n).symm_apply_eq.mpr
    apply Fin.ext
    change n+(n+(i.val*n+j.val)) = n+(n+(j.val+n*i.val))
    rw [Nat.mul_comm,Nat.add_comm (n*i.val)]

end Grid.FixedGreedy
