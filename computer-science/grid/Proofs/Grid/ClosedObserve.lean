import Grid.ClosedDebug

/-! The array observer and the finite tape step produce exactly the same
output and final label. The observer retains output solely for testing. -/
namespace Grid.Closed.Machine

private theorem lookup_size (m : Machine r) : m.toArray.size = m.length := by
  change m.toArray.data.length = m.length
  rw [Array.data_toArray]

private theorem lookup_get (m : Machine r) (j : ℕ) (h : j < m.toArray.size) :
    m.get? j = some (m.toArray[j]) := by
  have ht : m.toArray.data.get? j = some (m.toArray[j]) := List.get?_eq_get h
  rwa [Array.data_toArray] at ht

theorem observed_go (m : Machine r) (k j : ℕ) (s : ArrayStore r) (a : List Bool) :
    observed.go m.toArray k j s a = (m.run k ⟨j,s.store⟩).map
      (fun (b,t) => (a.reverse++b,t.pc)) := by
  induction k generalizing j s a with
  | zero =>
    by_cases h : j < m.toArray.size
    · simp only [observed.go,if_pos h,Machine.run,lookup_get m j h,Option.map]
    · have h₀ : m.get? j = none := List.get?_eq_none.mpr (by rw [← lookup_size]; omega)
      simp only [observed.go,if_neg h,Machine.run,h₀,Option.map,List.append_nil]
  | succ k ih =>
    by_cases h : j < m.toArray.size
    · have h₀ := lookup_get m j h
      rw [observed.go,dif_pos h,Machine.run]
      cases he : m.toArray[j] with
      | act op next =>
        simp only [step,h₀,he,Option.bind_some,Instruction.next,Instruction.output,ih,ArrayStore.apply_store]
        cases hr : m.run k ⟨next,op.next s.store⟩ <;> simp [hr,List.reverse_append,List.append_assoc]
      | jumpIf b yes no =>
        simp only [step,h₀,he,Option.bind_some,Instruction.next,Instruction.output,ih]
        cases hr : m.run k ⟨if b.eval s.store then yes else no,s.store⟩ <;> simp [hr]
    · have h₀ : m.get? j = none := List.get?_eq_none.mpr (by rw [← lookup_size]; omega)
      simp only [observed.go,dif_neg h,Machine.run,step,h₀,Option.none_bind,Bind.bind,Option.bind,Option.map,List.append_nil]

theorem observed_exact (m : Machine r) (x : List Bool) (k : ℕ) :
    m.observed x k = (m.run k ⟨0,Store.start r x⟩).map (fun (b,t) => (b,t.pc)) := by
  simp [observed,observed_go]

end Grid.Closed.Machine
