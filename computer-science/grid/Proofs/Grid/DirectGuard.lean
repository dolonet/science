import Grid.DirectFast

/-! A total bit entry point. The initial scan checks numeric ranges.
Correctness is asserted for the promised rectangular presentations.
Passing the range test alone does not certify rectangularity. -/
namespace Grid.Physical.Direct
open Finset Succinct SuccinctCost Scan
open ScanDigits (SignedRow signedSum)
open Dispatch (Tree)
variable {d B m t i j k : ℕ} {n : Fin d → ℤ}
variable {X : Finset (Point (Fin d))} {l : List (Raw (Fin d) B)}
variable {D : Tape X l} {F : Book D}
variable {E : Tape (screen n) l}

def scanAll (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => if p n then scanAll p n else false

theorem all_spec (p : ℕ → Bool) (n : ℕ) :
    scanAll p n = true ↔ ∀ i < n, p i = true := by
  induction n with
  | zero => simp [scanAll]
  | succ n ih =>
    rw [scanAll]
    split
    · next h =>
      rw [ih]
      exact ⟨fun g i hi => if e : i = n then e.symm ▸ h else g i (by omega),
        fun g i hi => g i (by omega)⟩
    · next h => exact ⟨fun e => by contradiction,fun g => False.elim (h (g n (by omega)))⟩

def safeSide (bits : List Bool) (i : ℕ) (u : Side) :=
  let n := lengthAt bits (some i) u
  Decidable.decide (n ≤ (sizes bits).bound) &&
    scanAll (fun j => Decidable.decide (numberAt bits (some i) u j < (sizes bits).cells)) n

def safe (bits : List Bool) :=
  let h := sizes bits
  Decidable.decide (h.cells ≤ h.bound) && Decidable.decide (h.terms ≤ h.bound) &&
    scanAll (fun i => safeSide bits i .pos && safeSide bits i .neg) h.terms

theorem safe_spec (bits : List Bool) : safe bits = true ↔ Legal bits := by
  simp only [safe,safeSide,Bool.and_eq_true,decide_eq_true_eq,all_spec,Legal]
  constructor
  · rintro ⟨⟨hc,ht⟩,h⟩
    refine ⟨hc,ht,fun i u => ?_,fun i u => ?_⟩
    · cases u
      · exact (h i.val i.isLt).1.1
      · exact (h i.val i.isLt).2.1
    · cases u
      · exact (h i.val i.isLt).1.2
      · exact (h i.val i.isLt).2.2
  · rintro ⟨hc,ht,hl,hr⟩
    exact ⟨⟨hc,ht⟩,fun i hi =>
      ⟨⟨hl ⟨i,hi⟩ _,hr ⟨i,hi⟩ _⟩,⟨hl ⟨i,hi⟩ _,hr ⟨i,hi⟩ _⟩⟩⟩

def checkBits (bits : List Bool) (b : Engine) (p : Program) (s : List Bool) :=
  if h : safe bits then some (decide bits ((safe_spec _).mp h) b p s) else none

theorem checkBits_eq (P : Wire.Port F) (b : Engine) (p : Program) (s : List Bool) :
    checkBits P.bits b p s = some (Fetch.runTape P b p s) := by
  rw [checkBits,dif_pos ((safe_spec _).mpr (legal P)),decide_eq]

end Grid.Physical.Direct
