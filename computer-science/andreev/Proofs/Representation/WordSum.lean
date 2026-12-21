import WordArrayBuild
import MembershipField

namespace Andreev.Bit

variable {I : Type*} {A : Type} [Fintype A]
  {x : I → List A} {n p : I → ℕ}

private theorem concat_marks {C : Type} (f : C → ℕ) (l : List C) :
    l.bind (fun i => marks (f i)) = marks (l.map f).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.cons_bind, ih, List.map_cons, List.sum_cons, marks_add]

theorem WordTime.sumFin (f : ∀ t, Fin (n t) → ℕ)
    (count : WordTime x (fun t => marks (n t)))
    (elem : WordTime
      (fun k : (t : I) × Fin (n t) => wordPair (x k.1) (marks k.2.val))
      (fun k => marks (f k.1 k.2))) :
    WordTime x (fun t => marks (∑ i, f t i)) := by
  refine (WordTime.rangeBind (fun t i => marks (f t i)) count elem).congr
    (fun _ => rfl) ?_
  intro t
  rw [concat_marks,← List.ofFn_eq_map,List.sum_ofFn]

theorem val_sum_fin {m r : ℕ} [NeZero m] (f : Fin r → ZMod m) :
    (∑ i, f i).val = (∑ i, (f i).val) % m := by
  rw [← ZMod.val_natCast,Nat.cast_sum]
  simp only [ZMod.natCast_zmod_val]

theorem WordTime.sumMod [∀ i, NeZero (p i)] (f : ∀ t, Fin (n t) → ZMod (p t))
    (base : WordTime x (fun t => marks (p t)))
    (count : WordTime x (fun t => marks (n t)))
    (elem : WordTime
      (fun k : (t : I) × Fin (n t) => wordPair (x k.1) (marks k.2.val))
      (fun k => marks (f k.1 k.2).val)) :
    WordTime x (fun t => marks (∑ i, f t i).val) := by
  refine ((WordTime.sumFin (fun t i => (f t i).val) count elem).mod base).congr
    (fun _ => rfl) ?_
  intro t
  rw [val_sum_fin]

#print axioms WordTime.sumFin
#print axioms val_sum_fin
#print axioms WordTime.sumMod

end Andreev.Bit
