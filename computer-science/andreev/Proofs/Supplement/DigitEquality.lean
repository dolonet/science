import TourDigits

namespace Andreev.ShortTour

open Andreev.VNP

variable {B r : ℕ} {X I : Type} {u : X → I → Bool} {a b : X → Fin r → Fin B}

theorem scanned_eq (ha : Scanned u a) (hb : Scanned u b) :
    Checks u (1 + r * (2 + B^2 * 6)) (fun x => a x = b x) := by
  have one (i : Fin r) : Checks u (1+B^2*6) (fun x => a x i = b x i) := by
    have h := ((ha i).pair (hb i)).test (fun p => p.1 = p.2)
    simpa [pow_two] using h
  have h := (Checks.all one).congr (q := fun x => a x = b x) (fun _ => ⟨fun h => funext h, fun h i => congrFun h i⟩)
  rw [Fintype.card_fin] at h
  convert h using 2
  ring

theorem scanned_read (ha : Scanned u a) :
    Reads u (1+r*2) a := by
  intro w
  simpa only [Fintype.card_fin] using
    (Checks.all (fun i => ha i (w i))).congr (q := fun x => a x = w)
      (fun _ => ⟨fun h => funext h, fun h i => congrFun h i⟩)

theorem scanned_table {A : Type} {table : X → A → Fin B} (read : ∀ i, Reads u 1 (fun x => table x i))
    (ix : Fin r → A) : Scanned u (fun x i => table x (ix i)) :=
  fun i => read (ix i)

#print axioms scanned_eq
#print axioms scanned_read
#print axioms scanned_table

end Andreev.ShortTour
