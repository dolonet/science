import WordMultiply

namespace Andreev.Bit

variable {I : Type*} {A B : Type} [Fintype A] [Fintype B]
  {x : I → List A} {w : I → List B} {n : I → ℕ}

theorem WordTime.drop (f : WordTime x w) (g : WordTime x (fun t => marks (n t))) :
    WordTime x (fun t => (w t).drop (n t)) := by
  obtain ⟨p,hp⟩ := f.size
  let v (t : I) (j : ℕ) := (w t).drop (n t - j)
  suffices run : WordTime x (fun t => v t 0) by simpa [v] using run
  refine WordTime.countdown v p g ?_ ?_ ?_
  · simpa [v] using f
  · intro t j _
    simp only [v, List.length_drop]
    exact (Nat.sub_le _ _).trans (hp t)
  · let tick := fun k : (t : I) × Fin (n t) => k.2.val+1
    let en := fun k : (t : I) × Fin (n t) => x k.1
    let value := fun k : (t : I) × Fin (n t) => v k.1 (tick k)
    refine ((WordTime.acc tick en value).trans (WordTime.tail _)).congr (fun _ => rfl) ?_
    intro k
    dsimp only [v,value,tick]
    rw [List.tail_drop,show n k.1 - (k.2.val+1) + 1 = n k.1 - k.2.val by
      have := k.2.isLt
      omega]

theorem WordTime.firstOption (w : I → List B) :
    WordTime w (fun t => [(w t).get? 0]) := by
  let δ : Option B → B → Option B × List (Option B) :=
    fun s b => (s.orElse (fun _ => some b),[])
  have stable (b : B) (xs : List B) :
      streamEval (some b) δ (fun s => [s]) xs = [some b] := by
    induction xs with
    | nil => rfl
    | cons _ _ ih => exact ih
  refine (WordTime.stream w none δ (fun s => [s])).congr (fun _ => rfl) ?_
  intro t
  cases w t with
  | nil => rfl
  | cons b xs => exact stable b xs

theorem WordTime.lookup (f : WordTime x w) (g : WordTime x (fun t => marks (n t))) :
    WordTime x (fun t => [(w t).get? (n t)]) := by
  simpa only [List.get?_drop,Nat.add_zero] using
    (f.drop g).trans (WordTime.firstOption _)

theorem WordTime.fetch (f : WordTime x w) (g : WordTime x (fun t => marks (n t)))
    {y : I → B} (h : ∀ t, (w t).get? (n t) = some (y t)) :
    WordTime x (fun t => [y t]) := by
  refine ((f.lookup g).trans (WordTime.filterMap _ id)).congr (fun _ => rfl) ?_
  intro t
  rw [h]
  rfl

theorem WordTime.ofFn {r : I → ℕ} (f : ∀ t, Fin (r t) → B) (i : ∀ t, Fin (r t))
    (hf : WordTime x (fun t => List.ofFn (f t)))
    (hi : WordTime x (fun t => marks (i t).val)) :
    WordTime x (fun t => [f t (i t)]) := by
  refine hf.fetch hi ?_
  intro t
  simp [List.ofFnNthVal, (i t).isLt]

#print axioms WordTime.drop
#print axioms WordTime.firstOption
#print axioms WordTime.lookup
#print axioms WordTime.fetch
#print axioms WordTime.ofFn

end Andreev.Bit
