import PackSignals
import LaneChildSite

namespace Andreev.Bit

abbrev PanelBit (d : ℕ) :=
  (Bool × PackIndex d × Bool) ⊕ Fin 1 ⊕ (Bool × PackIndex d × Bool) ⊕ (Bool × Bool)

abbrev Panel (d : ℕ) := PackSite d → PanelBit d → Bool

def panelNumber (d : ℕ) : Numbering (PanelBit d) :=
  let pair := Numbering.bool.prod ((placeNumber d).prod Numbering.bool)
  pair.sum ((Numbering.fin 1).sum (pair.sum (Numbering.bool.prod Numbering.bool)))

theorem panel_width (d : ℕ) : (panelNumber d).size = 32 * packSlots d + 5 := by
  change 2*(packSlots d*4*2) + (1 + (2*(packSlots d*4*2) + 2*2)) = _
  ring

variable {s d : ℕ}

def rootSite (d i : ℕ) : PackSite d :=
  (⟨blockWord d d 0 i, blockWord_lt le_rfl (by simp) _⟩,0)

def parentPort {h v : ℕ} (ht : h+1 ≤ d) (vt : v < 2^(d-(h+1))) (b : Bool)
    (j : Fin (portWidth h)) : Lane d :=
  atLane ht vt ⟨2*j.val + b.toNat,by
    rw [portWidth_succ]
    have := j.isLt
    have hb : b.toNat ≤ 1 := by cases b <;> decide
    omega⟩

def childPort {h v : ℕ} (ht : h+1 ≤ d) (vt : v < 2^(d-(h+1))) (b : Bool)
    (j : Fin (portWidth h)) : Lane d :=
  atLane (Nat.le_of_succ_le ht) (portPath_valid ht vt b) j

def Panel.code (p : Panel d) (a : Lane d) (send : Bool) : Fin 4 :=
  readCode (p a.cell (.inr (.inr (.inl (false,a.place,send)))))
    (p a.cell (.inr (.inr (.inl (true,a.place,send)))))

def Panel.invert (p : Panel d) {h v : ℕ} (ht : h+1 ≤ d) (vt : v < 2^(d-(h+1)))
    (b : Bool) (j : Fin (portWidth h)) (up : Bool) :=
  p (parentPort ht vt b j).cell (.inl (b,(childPort ht vt b j).place,up))

def Panel.program (p : Panel d) (s : ℕ) : RootProgram s where
  graph := {
    ret := fun h v j => if ok : h ≤ d ∧ v < 2^(d-h) then
      p.code (atLane ok.1 ok.2 j) false else 0
    send := fun h v b j => if ok : h+1 ≤ d ∧ v < 2^(d-(h+1)) then
      p.code (parentPort ok.1 ok.2 b j) true else 0
    up := fun h v b j => if ok : h+1 ≤ d ∧ v < 2^(d-(h+1)) then
      p.invert ok.1 ok.2 b j true else false
    down := fun h v b j => if ok : h+1 ≤ d ∧ v < 2^(d-(h+1)) then
      p.invert ok.1 ok.2 b j false else false }
  op i a b := p (rootSite d i) (.inr (.inr (.inr (a,b))))
  flip i := p (rootSite d i.val) (.inr (.inl 0))
  pad i := p (rootSite d i.val) (.inr (.inr (.inr (false,false))))

#print axioms panel_width
#print axioms rootSite
#print axioms Panel.program

end Andreev.Bit
