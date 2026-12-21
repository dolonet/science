import LayerProgram

namespace Andreev.Direct

variable {d : ℕ}

theorem adjacent_roles (b : TimeIndex d) (i : Position d) {c c' : Bool}
    (roles : c ≠ c') : Adjacent (b,i,c) (b,i,c') := by
  refine Or.inl ⟨rfl, ?_, fun _ _ => rfl⟩
  intro eq
  exact roles (congrArg (fun p : Place d => p.2.2) eq)

theorem adjacent_clock_ends (hd : 0 < d) {a b : TimeIndex d}
    (time : b.val = a.val + 1) (i : Position d) (c c' : Bool) :
    let u := lowSite hd a.val i
    let v := highSite hd a.val i
    Adjacent (b,u,c) (b,v,c') ∧ Adjacent (b,v,c') (b,u,c) := by
  dsimp only
  have distinct := (clock_sites hd a.val i).1
  have lowBit := (clock_pairs hd a.val i).2
  have eqBits (k : Fin d) (hk : k.val ≠ 0) :
      physical (b,lowSite hd a.val i,c) k = physical (b,highSite hd a.val i,c') k := by
    unfold physical
    simp only [time]
    by_contra diff
    exact hk ((lowBit k).mp diff)
  have different : (b,lowSite hd a.val i,c) ≠ (b,highSite hd a.val i,c') := by
    intro eq
    exact distinct (congrArg (fun p : Place d => p.2.1) eq)
  exact ⟨Or.inl ⟨rfl, different, eqBits⟩,
    Or.inl ⟨rfl, Ne.symm different, fun k hk => (eqBits k hk).symm⟩⟩

theorem adjacent_clock_step (hd : 0 < d) {a b : TimeIndex d}
    (time : b.val = a.val + 1) (i : Position d) {j k : Position d}
    (hj : j = lowSite hd a.val i ∨ j = highSite hd a.val i)
    (hk : k = lowSite hd a.val i ∨ k = highSite hd a.val i) (c : Bool) :
    Adjacent (b,j,c) (a,k,false) := by
  refine Or.inr ⟨Or.inl time.symm, rfl, ?_⟩
  simpa only [physical, time] using (clock_pairs hd a.val i).1 k hk j hj

theorem layer_sites (hd : 0 < d) {a b : TimeIndex d} (time : b.val = a.val + 1)
    (i : Position d) (c : Bool) (s : Source d) (h : s ∈ stepRead hd a.val i c) :
    Adjacent (b,i,c) (sourcePlace a b s) := by
  have site := (clock_sites hd a.val i).2.1
  have across {k : Position d} := adjacent_clock_step hd time i (k := k) site
  by_cases active : levelAt d a.val < groupAt d a.val
  · by_cases low : i = lowSite hd a.val i
    · have output (role : Bool) : (b,i,role) = (b,lowSite hd a.val i,role) :=
        congrArg (fun j => (b,j,role)) low
      cases c
      · simp only [stepRead, if_pos active, if_pos low, Bool.false_eq_true, if_false,
          List.mem_singleton] at h
        rw [h, output]
        exact (adjacent_clock_ends hd time i false false).1
      · simp only [stepRead, if_pos active, if_pos low, if_true, List.mem_cons,
          List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl
        · exact across (Or.inr rfl) true
        · rw [output]
          exact adjacent_roles b _ (by decide)
    · have output (role : Bool) : (b,i,role) = (b,highSite hd a.val i,role) :=
        congrArg (fun j => (b,j,role)) (site.resolve_left low)
      cases c
      · simp only [stepRead, if_pos active, if_neg low, Bool.false_eq_true, if_false,
          List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl
        · exact across (Or.inl rfl) false
        · exact across (Or.inr rfl) false
        · rw [output]
          exact (adjacent_clock_ends hd time i false false).2
      · simp only [stepRead, if_pos active, if_neg low, if_true, List.mem_cons,
          List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl
        · rw [output]
          exact (adjacent_clock_ends hd time i true true).2
        · exact across (Or.inl rfl) true
        · rw [output]
          exact (adjacent_clock_ends hd time i false true).2
  · cases c
    · simp only [stepRead, if_neg active, Bool.false_eq_true, if_false, List.mem_singleton] at h
      rw [h]
      exact across site false
    · simp [stepRead, active] at h

end Andreev.Direct

#print axioms Andreev.Direct.adjacent_roles
#print axioms Andreev.Direct.adjacent_clock_ends
#print axioms Andreev.Direct.adjacent_clock_step
#print axioms Andreev.Direct.layer_sites
