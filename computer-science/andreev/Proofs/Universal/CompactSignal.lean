import CompactMask
import CompactEnds
import SiteRule

namespace Andreev.Bit.Compact

variable {s d : ℕ}

noncomputable def feed (z : Records d) (x : Fin s → Bool) : Bits d
  | a, .inl r => signalPanel z x a (.inl r)
  | a, .inr (.inl r) => signalPanel z x a (.inr (.inl r))
  | _, .inr (.inr _) => false

noncomputable def combine (z : Records d) (x : Fin s → Bool)
    (p : Program s d) : Program s d :=
  fun i => xor (feed z x (dest s d i).1 (dest s d i).2) (p i)

theorem fill_high (z : Records d) (x : Fin s → Bool) (p : Program s d)
    (a : PackSite d) (c : (Fin (packSlots d) × Fin 6) ⊕ (Bool × Bool)) :
    fill (combine z x p) a (.inr (.inr c)) = fill p a (.inr (.inr c)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [fill,truthBit_iff]
  apply exists_congr
  intro i
  apply and_congr_right
  intro eq
  simp only [combine,eq,feed,Bool.false_xor]

/-- Supply a full view to the older site predicate. Differences at unused
coordinates need not vanish. We prove that the program cannot see them. -/
noncomputable def effective (z : Records d) (x : Fin s → Bool) (p : Program s d) :
    Panel d :=
  fun a i => xor (signalPanel z x a i) (panel (combine z x p) a i)

theorem effective_observed (z : Records d) (x : Fin s → Bool) (p : Program s d) :
    observed z x (effective z x p) = panel (combine z x p) := by
  funext a i
  simp only [observed,effective]
  cases signalPanel z x a i <;> cases panel (combine z x p) a i <;> rfl

theorem effective_code (z : Records d) (x : Fin s → Bool)
    (p : Program s d) (a : Lane d) (b : Bool) :
    (effective z x p).code a b = (panel p).code a b := by
  have he (r : Bool) : effective z x p a.cell (.inr (.inr (.inl (r,a.place,b)))) =
      panel (combine z x p) a.cell (.inr (.inr (.inl (r,a.place,b)))) := by
    simp only [effective,signalPanel,Bool.false_xor]
  change readCode _ _ = _
  rw [he,he]
  change (panel (combine z x p)).code a b = _
  rw [panel_code, panel_code]
  simp only [control,fill_high]

theorem effective_invert (big : 2*s < 2^d) (z : Records d) (x : Fin s → Bool)
    (p : Program s d) {h v : ℕ} (ht : h+1 ≤ d) (vt : v < 2^(d-(h+1)))
    (b : Bool) (j : Fin (portWidth h)) (t : Bool) :
    (effective z x p).invert ht vt b j t = (panel p).invert ht vt b j t := by
  let a := (parentPort ht vt b j).cell
  let q := (childPort ht vt b j).place
  change xor (signalPanel z x a (.inl (b,q,t)))
    ((panel (combine z x p)).invert ht vt b j t) = _
  rw [panel_mask big,panel_mask big,combine,mask_place]
  change xor (signalPanel z x a (.inl (b,q,t)))
    (xor (signalPanel z x a (.inl (b,q,t))) _) = _
  generalize p (.inr (.inl (inner ht vt j,b,pair j,t))) = u
  cases signalPanel z x a (.inl (b,q,t)) <;> cases u <;> rfl

theorem effective_input (big : 2*s < 2^d) (z : Records d) (x : Fin s → Bool)
    (p : Program s d) (i : Fin s) :
    ((effective z x p).program s).flip i = ((panel p).program s).flip i := by
  change xor (privateInput x (rootSite d i.val))
    (((panel (combine z x p)).program s).flip i) = _
  rw [panel_flip big,panel_flip big,combine]
  change xor (privateInput x (rootSite d i.val))
    (xor (privateInput x (rootSite d i.val)) _) = _
  generalize p (.inr (.inr (.inr (.inr (i,true))))) = u
  cases privateInput x (rootSite d i.val) <;> cases u <;> rfl

#print axioms effective_observed
#print axioms effective_code
#print axioms effective_invert
#print axioms effective_input

end Andreev.Bit.Compact
