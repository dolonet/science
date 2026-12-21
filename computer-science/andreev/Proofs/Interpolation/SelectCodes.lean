import ChildMatch

namespace Andreev.Bit

variable {n m : ℕ}

noncomputable def ForwardMatch.answer (p : ForwardMatch n) (S : Fin n → Bool) (j : Fin n) :=
  truthBit (∃ i, p.link i j ∧ S i = true)

noncomputable def ForwardMatch.sendCode (p : ForwardMatch n) (b : Bool) (a : Fin m) : Fin 4 := by
  classical
  exact if ∃ i j, p.request b i j ∧ i.val = 2*a.val then 1
    else if ∃ i j, p.request b i j ∧ i.val = 2*a.val+1 then 2 else 0

noncomputable def ForwardMatch.returnCode (p : ForwardMatch n) (j : Fin n) : Fin 4 := by
  classical
  exact if ∃ i, p.link i j ∧ i.val / 2 = j.val / 2 then 1
    else if ∃ i, p.request false i j then 2
    else if ∃ i, p.request true i j then 3 else 0

def halfIndex (h : n = 2*m) (i : Fin n) : Fin m := ⟨i.val/2, by omega⟩

def halfLeft (h : n = 2*m) (a : Fin m) : Fin n := ⟨2*a.val, by omega⟩

def halfRight (h : n = 2*m) (a : Fin m) : Fin n := ⟨2*a.val+1, by omega⟩

def sendBit (h : n = 2*m) (S : Fin n → Bool) (a : Fin m) (c : Fin 4) : Bool :=
  if c = 1 then S (halfLeft h a) else if c = 2 then S (halfRight h a) else false

def returnBit (h : n = 2*m) (S : Fin n → Bool) (r : Bool → Fin m → Bool)
    (j : Fin n) (c : Fin 4) : Bool :=
  if c = 1 ∧ j.val % 2 = 1 then S (halfLeft h (halfIndex h j))
  else if c = 2 then r false (halfIndex h j)
  else if c = 3 then r true (halfIndex h j) else false

#print axioms ForwardMatch.answer
#print axioms ForwardMatch.sendCode
#print axioms ForwardMatch.returnCode
#print axioms sendBit
#print axioms returnBit

end Andreev.Bit
