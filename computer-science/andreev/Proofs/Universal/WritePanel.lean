import SitePanel

namespace Andreev.Bit

variable {s d : ℕ}

def returnDigit (σ : Setting s d) (high : Bool) (a : Lane d) : Bool :=
  σ (slot s d (.inl (a, high)))

def sendDigit (σ : Setting s d) (high : Bool) (a : Lane d) : Bool :=
  if l : 0 < a.h then
    σ (slot s d (.inr (.inl (a.child l (decide (a.j % 2 = 1)),high)))) else false

def topDigit (σ : Setting s d) (r : Fin (2^d)) (a b : Bool) : Bool :=
  if h : r.val < s then
    if a = false ∧ b = false then
      σ (slot s d (.inr (.inr (.inr ⟨r.val,h⟩))))
    else false
  else σ (slot s d (.inr (.inr (.inl (r,a,b)))))

/-- The compiler requests zero flips. The truth table is unused at a data
block, so there is room for its padding flag. -/
noncomputable def writePanel (σ : Setting s d) : Panel d
  | _, .inl _ => false
  | _, .inr (.inl _) => false
  | p, .inr (.inr (.inl (hi,q,t))) => packSignals (returnDigit σ hi) (sendDigit σ hi) p q t
  | p, .inr (.inr (.inr (a,b))) => truthBit (∃ r : Fin (2^d),
      rootSite d r.val = p ∧ topDigit σ r a b = true)

theorem writePanel_code (σ : Setting s d) (a : Lane d) (t : Bool) :
    (writePanel σ).code a t =
      if t then readCode (sendDigit σ false a) (sendDigit σ true a) else getRet σ a := by
  simp only [Panel.code, writePanel, packSignals_at]
  cases t <;> rfl

#print axioms writePanel_code

end Andreev.Bit
