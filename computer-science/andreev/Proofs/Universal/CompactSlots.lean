import FieldPanel
import PanelBudget
import WrittenRoot

namespace Andreev.Bit.Compact

/-- A non-leaf block is indexed by depth from the root and the word
at that depth. There are two pairs of positions per block. -/
abbrev Inner (d : ℕ) := Fin d × Fin (2^d)
abbrev Tap (s d : ℕ) :=
  (Inner d × Fin 6) ⊕
  (Inner d × Bool × Fin 2 × Bool) ⊕
  (Fin (2^d) × Fin 5) ⊕
  (Fin (s+1) × Bool × Bool) ⊕ (Fin s × Bool)

/-- Order of fields at a site: two child records, the private input,
six selector bits per slot, and a four-entry root table. -/
abbrev Wire (d : ℕ) := (Bool × PackIndex d × Bool) ⊕ Fin 1 ⊕
  (Fin (packSlots d) × Fin 6) ⊕ (Bool × Bool)

def wireNumber (d : ℕ) : Numbering (Wire d) :=
  let pair := Numbering.bool.prod ((placeNumber d).prod Numbering.bool)
  pair.sum ((Numbering.fin 1).sum (((Numbering.fin (packSlots d)).prod
    (Numbering.fin 6)).sum (Numbering.bool.prod Numbering.bool)))

theorem width (d : ℕ) : (wireNumber d).size = 22 * packSlots d + 5 := by
  change 2*(packSlots d*4*2) + (1 + (packSlots d*6 + 2*2)) = _
  ring

theorem room (d : ℕ) : 22 * packSlots d + 5 ≤ d + 27 := by
  unfold packSlots
  omega

theorem switches (s d : ℕ) :
    Fintype.card (Tap s d) = (14*d+5)*2^d + 4*(s+1) + 2*s := by
  simp only [Tap, Inner, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool]
  ring

variable {s d m : ℕ}

def index (fit : 22 * packSlots d + 5 ≤ m) : Wire d ↪ Fin m :=
  (wireNumber d).elem.symm.toEmbedding.trans
    (Fin.castLEEmb ((width d).le.trans fit))

def site (a : Fin (2^d)) (j : ℕ) : PackSite d :=
  (a,⟨j%64,Nat.mod_lt _ (by decide)⟩)

def bank {j d : ℕ} (h : j ≤ d) : Fin (packSlots d) :=
  ⟨j/64, by unfold packSlots; omega⟩

/-- Leading bit of a nonempty word. The selector of the child half
depends on this bit, while the position in that half is the pair. -/
def leading (a : Fin (2^d)) : ℕ := 2*a.val / 2^d

theorem leading_lt (a : Fin (2^d)) : leading a < 2 := by
  apply (Nat.div_lt_iff_lt_mul (by positivity : 0 < (2:ℕ)^d)).2
  omega

def childPin (w : Fin (2^d)) (r : Fin 2) : Fin 4 :=
  ⟨2 * leading w + r.val, by have := leading_lt w; omega⟩

def dest (s d : ℕ) : Tap s d → PackSite d × Wire d
  | .inl ((j,w),k) =>
      (site w j, .inr (.inr (.inl (bank j.isLt.le,k))))
  | .inr (.inl ((j,w),b,r,t)) =>
      (site w j, .inl (b,(bank (show j.val+1 ≤ d from j.isLt),childPin w r),t))
  | .inr (.inr (.inl (w,k))) =>
      (site w d, .inr (.inr (.inl (bank le_rfl,k.castSucc))))
  | .inr (.inr (.inr (.inl (i,x,y)))) =>
      (rootSite d (s+i.val), .inr (.inr (.inr (x,y))))
  | .inr (.inr (.inr (.inr (i,b)))) =>
      (rootSite d i.val, if b then .inr (.inl 0) else .inr (.inr (.inr (false,false))))

#print axioms switches
#print axioms width
#print axioms room
#print axioms dest

end Andreev.Bit.Compact
