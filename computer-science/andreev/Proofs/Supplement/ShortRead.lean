import DigitEquality
import DigitCompare
import RadixBounds

namespace Andreev.ShortTour

open Andreev.VNP

variable {B : ℕ} {X I : Type} {u : X → I → Bool} {a b : X → ℕ}

def Short (u : X → I → Bool) (B : ℕ) (a : X → ℕ) :=
  ∃ w : X → Fin 4 → Fin B, Scanned u w ∧ ∀ x, value 4 (w x) = a x

def PairScan (u : X → I → Bool) (B P : ℕ) (a : X → ℕ) :=
  Short u B (fun x => a x / P) ∧ Short u B (fun x => a x % P)

theorem Short.const {z : ℕ} (h : z < B^4) : Short u B (fun _ => z) := by
  obtain ⟨w,hw⟩ := value_exists B 4 z h
  exact ⟨_,scanned_const w,fun _ => hw⟩

theorem Short.reads (h : Short u B a) : Reads u 9 a := by
  obtain ⟨w,hw,e⟩ := h
  intro z
  by_cases hz : z < B^4
  · obtain ⟨v,hv⟩ := value_exists B 4 z hz
    refine (scanned_read hw v).congr ?_
    intro x
    rw [← e,← hv,(value_injective B 4).eq_iff]
  · refine ((Checks.const False).mono (by decide : 1 ≤ 9)).congr ?_
    intro x
    have le : a x < B^4 := (e x) ▸ value_lt (w x)
    exact ⟨False.elim,fun eq => hz (eq ▸ le)⟩

theorem Short.same (ha : Short u B a) (hb : Short u B b) :
    Checks u (1000*(B+1)^2) (fun x => a x = b x) := by
  obtain ⟨v,hv,ea⟩ := ha
  obtain ⟨w,hw,eb⟩ := hb
  refine ((scanned_eq hv hw).mono ?_).congr ?_
  · nlinarith [Nat.zero_le B, Nat.zero_le (B^2)]
  · intro x
    rw [← ea,← eb,(value_injective B 4).eq_iff]

theorem Short.lt (ha : Short u B a) (hb : Short u B b) :
    Checks u (1000*(B+1)^2) (fun x => a x < b x) := by
  obtain ⟨v,hv,ea⟩ := ha
  obtain ⟨w,hw,eb⟩ := hb
  exact (digit_lt le_rfl hv hw).congr (by intro x; rw [ea,eb])

#print axioms Short.const
#print axioms Short.reads
#print axioms Short.same
#print axioms Short.lt

end Andreev.ShortTour
