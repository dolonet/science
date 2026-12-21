import LaneTime
import LocalRoute

namespace Andreev.Bit

abbrev ProgramSlot (s d : ℕ) :=
  (Lane d × Bool) ⊕ (Lane d × Bool) ⊕ (Fin (2^d) × Bool × Bool) ⊕ Fin s

def programNumber (s d : ℕ) : Numbering (ProgramSlot s d) :=
  let pair := (laneNumber d).prod Numbering.bool
  let op := (Numbering.fin (2^d)).prod (Numbering.bool.prod Numbering.bool)
  pair.sum (pair.sum (op.sum (Numbering.fin s)))

def programSize (s d : ℕ) := (programNumber s d).size

def codeDigit (c : Fin 4) (high : Bool) : Bool :=
  if high then decide (2 ≤ c.val) else decide (c.val % 2 = 1)

def readCode (lo hi : Bool) : Fin 4 :=
  if hi then (if lo then 3 else 2) else (if lo then 1 else 0)

theorem code_roundtrip (c : Fin 4) :
    readCode (codeDigit c false) (codeDigit c true) = c := by
  revert c
  decide

theorem programSize_eq (s d : ℕ) :
    programSize s d = 4*laneSize d + 4*2^d + s := by
  change laneSize d * 2 + (laneSize d * 2 + (2^d * (2*2) + s)) = _
  ring

theorem program_bound {s : ℕ} (hs : 2 ≤ s) :
    programSize s (networkDepth s) ≤ 209 * (s * (Nat.log 2 s + 1)) := by
  rw [programSize_eq]
  have := lane_bound hs
  have := network_small hs
  have : s ≤ s * (Nat.log 2 s + 1) := Nat.le_mul_of_pos_right _ (by omega)
  omega

variable {s d : ℕ}

abbrev Setting (s d : ℕ) := Fin (programSize s d) → Bool

def slot (s d : ℕ) (u : ProgramSlot s d) : Fin (programSize s d) :=
  (programNumber s d).rank u

def getRet (σ : Setting s d) (a : Lane d) :=
  readCode (σ (slot s d (.inl (a,false)))) (σ (slot s d (.inl (a,true))))

def getSend (σ : Setting s d) (a : Lane d) :=
  readCode (σ (slot s d (.inr (.inl (a,false))))) (σ (slot s d (.inr (.inl (a,true)))))

def decodeProgram (σ : Setting s d) : RootProgram s where
  graph := {
    ret := fun h v j =>
      if ok : h ≤ d ∧ v < 2^(d-h) then getRet σ ⟨h,v,j.val,ok.1,ok.2,j.isLt⟩ else 0
    send := fun h v b j =>
      if ok : h < d ∧ v < 2^(d-(h+1)) then
        getSend σ ⟨h,portPath v b,j.val,ok.1.le,portPath_valid ok.1 ok.2 b,j.isLt⟩ else 0
    up := fun _ _ _ _ => false
    down := fun _ _ _ _ => false }
  op r a b := if ok : r < 2^d then
    σ (slot s d (.inr (.inr (.inl (⟨r,ok⟩,a,b))))) else false
  flip _ := false
  pad a := σ (slot s d (.inr (.inr (.inr a))))

#print axioms programNumber
#print axioms code_roundtrip
#print axioms programSize_eq
#print axioms program_bound
#print axioms decodeProgram

end Andreev.Bit
