import CompactDest
import SwapNetwork

namespace Andreev.Bit.Compact

variable {s d : ℕ}

abbrev Bits (d : ℕ) := PackSite d → Wire d → Bool
abbrev Program (s d : ℕ) := Tap s d → Bool

/-- Only selected bits enter the tests. In particular unselected coordinates
of the second reading are ignored even if they are nonzero. -/
noncomputable def fill (p : Program s d) : Bits d :=
  fun a i => truthBit (∃ j, dest s d j = (a,i) ∧ p j = true)

theorem fill_at (big : 2*s < 2^d) (p : Program s d) (j : Tap s d) :
    fill p (dest s d j).1 (dest s d j).2 = p j := by
  apply Bool.eq_iff_iff.mpr
  rw [fill,truthBit_iff]
  constructor
  · rintro ⟨k,hk,h⟩
    exact dest_injective big hk ▸ h
  · exact fun h => ⟨j,rfl,h⟩

def pairKey (r : Fin 2) (k : Fin 3) : Fin 6 :=
  ⟨3*r.val+k.val, by omega⟩

def leafKey {i : Fin 4} (k : Fin (swapLeafWidth i)) : Fin 5 :=
  ⟨if i.val = 1 then 0 else 2*i.val+k.val-3, by
    have := k.isLt
    unfold swapLeafWidth at this
    split_ifs at * <;> omega⟩

def leafCode (f : Fin 6 → Bool) (i : Fin 4) : Fin 4 :=
  let dig (k : Fin (swapLeafWidth i)) := f (leafKey k).castSucc
  readCode (swapLeafDigit dig false) (swapLeafDigit dig true)

def gateCode (f : Fin 6 → Bool) (i : Fin 4) (send : Bool) : Fin 4 :=
  let r : Fin 2 := ⟨i.val/2, by omega⟩
  let odd := decide (i.val%2 = 1)
  if send then swapSendCode (xor odd (f (pairKey r 0)))
  else if odd then
    if f (pairKey r 2) then 1 else swapReturnCode (!f (pairKey r 1))
  else swapReturnCode (f (pairKey r 1))

def control (a : PackSite d) (y : Wire d → Bool) (q : PackIndex d) (send : Bool) :
    Fin 4 :=
  let f (k : Fin 6) := y (.inr (.inr (.inl (q.1,k))))
  if q.1.val * 64 + a.2.val = d then leafCode f q.2
  else gateCode f q.2 send

/-- Decode locally into literal selectors. No extra switch is used for
the redundant bits of a selector. -/
def expand (a : PackSite d) (y : Wire d → Bool) : SiteView d
  | .inl z => y (.inl z)
  | .inr (.inl i) => y (.inr (.inl i))
  | .inr (.inr (.inl (hi,q,t))) => codeDigit (control a y q t) hi
  | .inr (.inr (.inr z)) => y (.inr (.inr (.inr z)))

noncomputable def panel (p : Program s d) : Panel d :=
  fun a => expand a (fill p a)

theorem panel_code (p : Program s d) (a : Lane d) (t : Bool) :
    (panel p).code a t = control a.cell (fill p a.cell) a.place t := by
  apply code_roundtrip

#print axioms fill_at
#print axioms panel_code
#print axioms gateCode
#print axioms leafCode

end Andreev.Bit.Compact
