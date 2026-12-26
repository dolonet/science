import Grid.DispatchBranches

/-! Running the machine to its specified output. The uniform clock
is twice the size bound. A finished return state is absorbing. -/
namespace Grid.Physical.Dispatch
open Finset Succinct SuccinctCost Scan
variable {B i j k m : ℕ} {α : Type}

variable {root : Tree α B} {f : Action α}

theorem good_many (a : Fold) (h : m ≤ B) (p : Fin m → Tree α B)
    (ih : ∀ i, Good f root (p i) k) : Good f root (.many a h p) k := by
  intro r e hr s
  have H := good_sequence a h p ih r e hr m le_rfl (ReaderStep.every a) s
  change Run _ _ _ _ _ (.ret r (Wire.loop a _ s).1,(Wire.loop a _ s).2) at H
  rw [Wire.loop_eq,ReaderStep.total] at H
  have he : step f root (.enter r,s) = (iter r a (ReaderStep.every a) m h,s) := by
    rw [first e]
    cases m <;> rfl
  exact ⟨_,by rw [Tree.weight]; omega,go he (show r.length ≤ k by omega) H⟩

theorem correct (f : Action α) (root t : Tree α B) (k : ℕ) : Good f root t k := by
  induction t with
  | leaf => exact good_leaf _ _ _ _
  | flip _ a => exact good_flip a
  | fork _ _ _ a b => exact good_fork _ a b
  | many _ _ _ ih => exact good_many _ _ _ ih

theorem drive_add (f : Action α) (root : Tree α B) (i j : ℕ) (x : Machine B) :
    drive f root (i+j) x = drive f root j (drive f root i x) := by
  induction i generalizing x with
  | zero => simp [drive]
  | succ i ih => rw [Nat.succ_add,drive,ih]; rfl

theorem finished (f : Action α) (root : Tree α B) (c : ℕ) (x : Bool) (s : List Bool) :
    drive f root c (.ret [] x,s) = (.ret [] x,s) := by
  induction c with
  | zero => rfl
  | succ _ ih => exact ih

theorem machine (f : Action α) (p : Tree α B) (k c : ℕ) (hp : p.height ≤ k)
    (hc : p.weight ≤ c) (s : List Bool) :
    drive f p (2*c) (.enter [],s) = (.ret [] (p.eval f s).1,(p.eval f s).2) ∧
    ∀ t, depth (drive f p t (.enter [],s)).1 ≤ k := by
  obtain ⟨m,hm,h⟩ := correct f p p k [] rfl (by simpa using hp) s
  have he (t : ℕ) (ht : m ≤ t) :
      drive f p t (.enter [],s) = (.ret [] (p.eval f s).1,(p.eval f s).2) := by
    rw [← Nat.add_sub_of_le ht,drive_add,h.value,finished]
  refine ⟨he _ (by omega),fun t => ?_⟩
  rcases le_total t m with ht|ht
  · exact h.peak ht
  · rw [he t ht]; exact Nat.zero_le _

end Grid.Physical.Dispatch
