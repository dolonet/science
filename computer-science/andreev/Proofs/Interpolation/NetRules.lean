import SlotTime
import CompileCorrect

namespace Andreev.Bit

abbrev NetVertex (s d : ℕ) := Lane d ⊕ Lane d ⊕ Fin (s+1)

def netNumber (s d : ℕ) : Numbering (NetVertex s d) :=
  (laneNumber d).sum ((laneNumber d).sum (Numbering.fin (s+1)))

def lastSignal (d : ℕ) := (portWidth d + 1) * (2*d+2)

def netKey (s d : ℕ) : NetVertex s d → ℕ
  | .inl a => returnKey d a.h a.j
  | .inr (.inl a) => sourceKey d a.h a.j
  | .inr (.inr i) => lastSignal d + 1 + i.val

abbrev NetRule (s d t : ℕ) :=
  BitRule (Fin 6) (programSize s d + s) (NetVertex s d) (netKey s d) t

abbrev NetWire (s d : ℕ) :=
  PlanWire (programSize s d + s) (NetVertex s d)

variable {s d : ℕ}

def cfgWire (u : ProgramSlot s d) : NetWire s d := .inl (Fin.castAdd s (slot s d u))
def datumWire (i : Fin s) : NetWire s d := .inl (Fin.natAdd (programSize s d) i)
def offWire : NetWire s d := .inr (.inl ())
def retWire (a : Lane d) : NetWire s d := .inr (.inr (.inl a))
def srcWire (a : Lane d) : NetWire s d := .inr (.inr (.inr (.inl a)))
def accWire (i : Fin (s+1)) : NetWire s d := .inr (.inr (.inr (.inr i)))

def netR (z : NetVertex s d → Bool) (a : Lane d) := z (.inl a)
def netS (z : NetVertex s d → Bool) (a : Lane d) := z (.inr (.inl a))
def netA (z : NetVertex s d → Bool) (i : Fin (s+1)) := z (.inr (.inr i))

@[simp] theorem cfgWire_val (σ : Setting s d) (x : Fin s → Bool) (z : NetVertex s d → Bool)
    (u : ProgramSlot s d) :
    planValue (Fin.append σ x) z (cfgWire u) = σ (slot s d u) := by
  simp [cfgWire, planValue]

@[simp] theorem datumWire_val (σ : Setting s d) (x : Fin s → Bool) (z : NetVertex s d → Bool)
    (i : Fin s) : planValue (Fin.append σ x) z (datumWire i) = x i := by
  simp [datumWire, planValue]

def atLane {h v : ℕ} (ht : h ≤ d) (vt : v < 2^(d-h)) (j : Fin (portWidth h)) : Lane d :=
  ⟨h,v,j.val,ht,vt,j.isLt⟩

#print axioms netNumber
#print axioms netKey
#print axioms cfgWire_val
#print axioms datumWire_val
#print axioms atLane

end Andreev.Bit
