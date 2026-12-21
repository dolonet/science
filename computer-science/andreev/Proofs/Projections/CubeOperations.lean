import CubeDegree

namespace Andreev.Modular

variable {I K : Type} [DecidableEq I] [Field K] {d e : ℕ} {f g : Finset I → K}

theorem Deg.congr (h : Deg I K d f) (he : ∀ x, f x = g x) : Deg I K d g := by
  rwa [← show f = g from funext he]

theorem Deg.fixed (a : K) : Deg I K d (fun _ => a) :=
  (Deg.const a).le (Nat.zero_le _)

theorem Deg.scale (h : Deg I K d f) (c : K) : Deg I K d (fun x => c * f x) := by
  simpa only [zero_add] using (Deg.const c).mul h

theorem Deg.sub (h : Deg I K d f) (k : Deg I K d g) :
    Deg I K d (fun x => f x - g x) := by
  simpa [sub_eq_add_neg] using h.add (k.scale (-1))

theorem Deg.flip [Fintype I] (h : Deg I K d f) :
    Deg I K d (fun x => f xᶜ) := by
  induction h with
  | const => exact Deg.const _
  | var i =>
      refine ((Deg.fixed 1).sub (Deg.var i)).congr ?_
      intro x
      by_cases hi : i ∈ x <;> simp [bit,hi]
  | add _ _ h k => exact h.add k
  | mul _ _ h k => exact h.mul k
  | le _ h k => exact k.le h

theorem Deg.sum {J : Type} (s : Finset J) (v : J → Finset I → K)
    (h : ∀ j ∈ s, Deg I K d (v j)) : Deg I K d (fun x => ∑ j ∈ s, v j x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Deg.fixed (d := d) (I := I) (0 : K))
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem Deg.prod {J : Type} (s : Finset J) (v : J → Finset I → K)
    (h : ∀ j ∈ s, Deg I K d (v j)) :
    Deg I K (s.card * d) (fun x => ∏ j ∈ s, v j x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Deg.const (I := I) (1 : K))
  | @insert a s ha ih =>
    simp only [Finset.prod_insert ha, Finset.card_insert_of_not_mem ha, add_mul, one_mul]
    rw [add_comm]
    exact (h a (Finset.mem_insert_self _ _)).mul (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem Deg.pow (h : Deg I K d f) (k : ℕ) :
    Deg I K (k*d) (fun x => f x ^ k) := by
  simpa using Deg.prod (Finset.range k) (fun _ => f) (fun _ _ => h)

theorem piece_degree (s : Finset I) : Deg I K s.card (piece s) := by
  have h := Deg.prod s (fun i => (bit i : Finset I → K)) (fun i _ => Deg.var i)
  rw [mul_one] at h
  refine h.congr (fun x => ?_)
  by_cases hs : s ⊆ x
  · rw [piece, if_pos hs]
    exact Finset.prod_eq_one (fun i hi => if_pos (hs hi))
  · obtain ⟨i,hi,hn⟩ := Finset.not_subset.mp hs
    rw [piece, if_neg hs]
    exact Finset.prod_eq_zero hi (if_neg hn)

#print axioms Deg.congr
#print axioms Deg.fixed
#print axioms Deg.scale
#print axioms Deg.sub
#print axioms Deg.flip
#print axioms Deg.sum
#print axioms Deg.prod
#print axioms Deg.pow
#print axioms piece_degree

end Andreev.Modular
