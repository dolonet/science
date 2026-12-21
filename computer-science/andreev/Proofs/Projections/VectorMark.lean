import SingleMark
import ReadValues
import SumCapture

namespace Andreev.VNP

open scoped Classical

variable {A B X I R V : Type} [Field R] {u : X → I → Bool}

noncomputable def stamps (y : A → B) (p : A × B) : Bool := mark (y p.1) p.2

theorem stamps_injective : Function.Injective (stamps (A := A) (B := B)) := by
  intro x y h
  exact funext fun a => mark_injective (funext fun b => congrFun h (a,b))

theorem stamps_read (a : A) : Reads (joinRead u (stamps (B := B))) 0 (fun x => x.2 a) := by
  intro b
  exact (Checks.bit (Sum.inr (a,b))).congr (fun _ => mark_true _ _)

def stampCost (n m : ℕ) := 1 + n * (1 + m * (1 + m * 3 + 1) + 1)

theorem stamps_valid [Fintype A] [Fintype B] :
    Checks id (stampCost (Fintype.card A) (Fintype.card B))
      (Set.range (stamps (A := A) (B := B))) := by
  have one (a : A) := (mark_valid (A := B)).pull (v := id)
    (fun z : A × B → Bool => fun b => z (a,b)) (fun b => (a,b)) (fun _ _ => rfl)
  refine (Checks.all one).congr ?_
  intro z
  constructor
  · intro h
    change ∀ a, ∃ y, mark y = (fun b => z (a,b)) at h
    choose y hy using h
    exact ⟨y, funext fun p => congrFun (hy p.1) p.2⟩
  · rintro ⟨y, rfl⟩ a
    exact ⟨y a, rfl⟩

theorem HasSum.vectors [Fintype A] [Fintype B] {s : ℕ} {g : X × (A → B) → MvPolynomial V R}
    (h : HasSum (joinRead u stamps) s g) :
    HasSum u (s + Fintype.card A * Fintype.card B +
      stampCost (Fintype.card A) (Fintype.card B) + 1) (fun x => ∑ y, g (x,y)) := by
  rw [← Fintype.card_prod]
  exact HasSum.capture stamps_injective stamps_valid h

theorem HasSum.choice [Fintype A] {s : ℕ} {g : X × A → MvPolynomial V R}
    (h : HasSum (joinRead u mark) s g) :
    HasSum u (s + Fintype.card A + (1+Fintype.card A*(1+Fintype.card A*3+1)) + 1)
      (fun x => ∑ y, g (x,y)) :=
  HasSum.capture mark_injective mark_valid h

theorem mark_read : Reads (joinRead u (mark (A := A))) 0 Prod.snd :=
  fun a => (Checks.bit (Sum.inr a)).congr (fun _ => mark_true _ _)

#print axioms stamps_injective
#print axioms stamps_read
#print axioms stamps_valid
#print axioms HasSum.vectors
#print axioms HasSum.choice
#print axioms mark_read

end Andreev.VNP
