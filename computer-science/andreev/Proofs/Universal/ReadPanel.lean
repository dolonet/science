import PanelCorrect

namespace Andreev.Bit

variable {s d h v : ℕ}

abbrev SiteView (d : ℕ) := PanelBit d → Bool

noncomputable def privateInput (x : Fin s → Bool) (a : PackSite d) : Bool :=
  truthBit (∃ i : Fin s, rootSite d i.val = a ∧ x i = true)

noncomputable def signalPanel (z : Records d) (x : Fin s → Bool) : Panel d
  | a, .inl (b,q,t) => z (a.next b) q t
  | a, .inr (.inl _) => privateInput x a
  | _, .inr (.inr _) => false

noncomputable def observed (z : Records d) (x : Fin s → Bool) (p : Panel d) : Panel d :=
  fun a i => xor (signalPanel z x a i) (p a i)

def localSignal (r : SiteRecord d) (a : Lane d) (t : Bool) : Bool := r a.place t

def localSlice (r : SiteRecord d) (ht : h ≤ d) (vt : v < 2^(d-h)) (t : Bool)
    (j : Fin (portWidth h)) : Bool := r (atLane ht vt j).place t

def localCode (y : SiteView d) (a : Lane d) (t : Bool) : Fin 4 :=
  readCode (y (.inr (.inr (.inl (false,a.place,t))))) (y (.inr (.inr (.inl (true,a.place,t)))))

def localChild (y : SiteView d) (ht : h+1 ≤ d) (vt : v < 2^(d-(h+1))) (t b : Bool)
    (j : Fin (portWidth h)) : Bool := y (.inl (b,(childPort ht vt b j).place,t))

def localOp (y : SiteView d) (a b : Bool) := y (.inr (.inr (.inr (a,b))))
def localInput (y : SiteView d) := y (.inr (.inl 0))

theorem observed_code (z : Records d) (x : Fin s → Bool) (p : Panel d)
    (a : Lane d) (t : Bool) :
    localCode (observed z x p a.cell) a t = p.code a t := by
  simp only [localCode,observed,signalPanel,Bool.false_xor,Panel.code]

theorem same_cell (ht : h ≤ d) (vt : v < 2^(d-h)) {i j : Fin (portWidth h)}
    (eq : i.val/4 = j.val/4) : (atLane ht vt i).cell = (atLane ht vt j).cell := by
  simp only [Lane.cell, atLane,eq]

theorem localSlice_eq (z : Records d) (ht : h ≤ d) (vt : v < 2^(d-h)) (t : Bool)
    {i j : Fin (portWidth h)} (eq : i.val/4 = j.val/4) :
    localSlice (z (atLane ht vt i).cell) ht vt t j =
      laneSlice (readSignal z t) ht vt j := by
  rw [same_cell ht vt eq]
  rfl

theorem privateInput_at (big : 2*s < 2^d) (x : Fin s → Bool) (i : Fin s) :
    privateInput x (rootSite d i.val) = x i := by
  apply Bool.eq_iff_iff.mpr
  rw [privateInput,truthBit_iff]
  constructor
  · rintro ⟨j,hj,h⟩
    have eq := @rootSite_injective d ⟨j.val, by omega⟩ ⟨i.val, by omega⟩ hj
    exact (show j = i from Fin.ext (congrArg (fun t : Fin (2^d) => t.val) eq)) ▸ h
  · exact fun h => ⟨i,rfl,h⟩

#print axioms observed_code
#print axioms same_cell
#print axioms localSlice_eq
#print axioms privateInput_at

end Andreev.Bit
