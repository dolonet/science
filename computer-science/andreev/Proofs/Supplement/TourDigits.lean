import VectorMark

namespace Andreev.ShortTour

open Andreev.VNP

variable {B r : ℕ} {X I : Type}

def value : (r : ℕ) → (Fin r → Fin B) → ℕ
  | 0, _ => 0
  | r+1, a => B * value r (Fin.tail a) + (a 0).val

def Scanned (u : X → I → Bool) (a : X → Fin r → Fin B) :=
  ∀ i, Reads u 1 (fun x => a x i)

theorem scanned_const {u : X → I → Bool} (a : Fin r → Fin B) :
    Scanned u (fun _ => a) := fun i => Reads.const (a i)

theorem scanned_tail {u : X → I → Bool} {a : X → Fin (r+1) → Fin B}
    (h : Scanned u a) : Scanned u (fun x => Fin.tail (a x)) :=
  fun i => h i.succ

#print axioms scanned_const
#print axioms scanned_tail

end Andreev.ShortTour
