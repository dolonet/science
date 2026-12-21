import ReadValues
import SumSelect

namespace Andreev.VNP

open MvPolynomial
open scoped Classical

variable {X I A V R : Type} [Field R] [Fintype A] {u : X → I → Bool}
  {a : X → A} {s : ℕ}

theorem Reads.atom (h : Reads u s a) (f : A → MvPolynomial V R) (hf : ∀ i, Atom (f i)) :
    HasSum u (1+Fintype.card A*(2*s+8+1)) (fun x => f (a x)) := by
  let v (x : X) (j : A) := if a x = j then f j else 1
  have one (j : A) : HasSum u (2*s+8) (fun x => v x j) :=
    HasSum.select (h j) (hf j) Atom.one
  refine (HasSum.prod one).congr ?_
  intro x
  simp [v, Finset.prod_ite_eq]

theorem Reads.scalar (h : Reads u s a) (f : A → R) :
    HasSum u (1+Fintype.card A*(2*s+8+1)) (fun x => (C (f (a x)) : MvPolynomial V R)) :=
  h.atom (fun i => C (f i)) (fun _ => Or.inl ⟨_,rfl⟩)

theorem Reads.power {D : ℕ} {a : X → Fin (D+1)} (h : Reads u s a)
    {p : MvPolynomial V R} (hp : Atom p) :
    HasSum u (1 + D*(2*(1+(D+1)*(s+3))+8+1)) (fun x => p ^ (a x).val) := by
  let v (x : X) (i : Fin D) := if i.val < (a x).val then p else 1
  have one (i : Fin D) : HasSum u (2*(1+(D+1)*(s+3))+8) (fun x => v x i) := by
    have hh := h.test (fun y => i.val < y.val)
    rw [Fintype.card_fin] at hh
    refine (HasSum.select hh hp Atom.one).congr ?_
    intro x
    by_cases hlt : i.val < (a x).val <;> simp [v, hlt]
  have z := HasSum.prod one
  rw [Fintype.card_fin] at z
  refine z.congr ?_
  intro x
  let b := a x
  have count : (Finset.univ.filter (fun i : Fin D => i.val < b.val)).card = b.val := by
    let j : Fin b.val ↪ Fin D := Fin.castLEEmb (Nat.le_of_lt_succ b.isLt)
    have he : Finset.univ.filter (fun i : Fin D => i.val < b.val) = Finset.univ.map j := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      exact ⟨fun hi => ⟨⟨i.val,hi⟩, rfl⟩, by rintro ⟨k, rfl⟩; exact k.isLt⟩
    rw [he, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  dsimp only [v]
  rw [← Finset.prod_filter, Finset.prod_const, count]

#print axioms Reads.atom
#print axioms Reads.scalar
#print axioms Reads.power

end Andreev.VNP
