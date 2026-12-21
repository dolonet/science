import DemandLimit
import DemandLinear
import DemandSeed
import AtomLookup
import VectorMark

namespace Andreev.VNP

open DG29.NW MvPolynomial
open scoped Classical

variable {V A R : Type} [Field R] {n D : ℕ}

abbrev PowerSlot (D : ℕ) := Fin (D+1)

noncomputable def quoteDemand (x : Fin n → MvPolynomial (V ⊕ A) R) (w : A → Bool)
    (d : ℕ) (e : Fin n → ℕ) := plug w (low d (demand x e))

def Priced (x : Fin n → MvPolynomial (V ⊕ A) R) (D s : ℕ) : Prop :=
  ∀ {Y I : Type} {u : Y → I → Bool} {w : Y → A → Bool}
    {d : Y → PowerSlot D} {e : Y → Fin n → PowerSlot D},
    (∀ i, Checks u 1 (fun y => w y i = true)) →
    Reads u 1 d → (∀ i, Reads u 1 (fun y => e y i)) →
    HasSum u s (fun y => quoteDemand x (w y) (d y).val (fun i => (e y i).val))

def lookupCost (D : ℕ) := 1 + ((D+1)*(D+1)*(D+1))*8

def refreshCost (n D L : ℕ) :=
  (1 + n*(1+(D+1)*(L+2)+1)) + 1 + n*(D+1) + stampCost n (D+1) + 1 +
    (1+(D+1)*(L+2)) + 1 + (D+1) + (1+(D+1)*(1+(D+1)*3+1)) + 1

theorem Priced.mono {x : Fin n → MvPolynomial (V ⊕ A) R} {s t : ℕ}
    (h : Priced x D s) (ht : s ≤ t) : Priced x D t :=
  fun hw hd he => (h hw hd he).mono ht

#print axioms Priced.mono

end Andreev.VNP
