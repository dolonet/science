import Grid.ComplexityProbes
import Grid.ComplexityCertificate

/-! # Appendix A. Probe complexity on finite windows

Every normalized search class admitting full-screen patches has the same
sharp probe bound. Taking the extra test to be equality of the mask to
its bounding box gives the rectangular-patch case on rectangular screens.
-/

namespace Grid.Recognition
open Finset Certificate Complexity.Probes

variable {G : Type} [AddCommGroup G] [DecidableEq G]
variable {X E : Finset G}

abbrev Restriction (G : Type) := Finset G → Finset G → Finset G → Prop

def AdmitsScreen (o : Anchor G) (X : Finset G) (r : Restriction G) : Prop :=
  ∀ A B, A ∪ B = o.norm X → r A B {o.loc X}

theorem admits_full (o : Anchor G) (hx : X.Nonempty) :
    AdmitsScreen o X (fun A B T => T = fits X (A ∪ B)) := by
  intro A B he
  rw [he, Anchor.norm, fits_shift hx, screen_fits o hx]
  simp [shift]

theorem admits_patch (o : Anchor G) (hx : X.Nonempty)
    (test : Finset G → Prop) (ht : test (o.norm X)) :
    AdmitsScreen o X (fun A B T => T = fits X (A ∪ B) ∧ test (A ∪ B)) :=
  fun A B he => ⟨admits_full o hx A B he, he.symm ▸ ht⟩

theorem screen_recognized (o : Anchor G) (hx : X.Nonempty) (he : E ⊆ X)
    (r : Restriction G) (hr : AdmitsScreen o X r) : Recognized o X {E} r := by
  have hn : shift E (-o.loc X) ∪ shift (X \ E) (-o.loc X) = o.norm X := by
    rw [← shift_union,union_sdiff_of_subset he]
    rfl
  refine ⟨_,_,_,(patch_valid hx he).rebase (-o.loc X),?_,?_,?_⟩
  · rw [hn,o.loc_norm hx]
  · have eq : shift {0} (- -o.loc X) = {o.loc X} := by simp [shift]
    rw [eq]
    exact hr _ _ hn
  · rw [rebase_table,patch_table he]

abbrev Addr (X : Finset G) := ↥X.powerset

def supports (X : Finset G) (t : Table (Addr X)) :=
  (Finset.univ.filter (fun E : Addr X => t E = true)).image Subtype.val

noncomputable def classify (o : Anchor G) (X : Finset G) (r : Restriction G)
    (t : Table (Addr X)) : Bool := by
  classical
  exact decide (Recognized o X (supports X t) r)

theorem sensitive (o : Anchor G) (hx : X.Nonempty) (r : Restriction G)
    (hr : AdmitsScreen o X r) : Sensitive (classify o X r) := by
  classical
  constructor
  · have h : ¬ Recognized o X ∅ r := by
      rintro ⟨A,B,T,hv,_,_,he⟩
      obtain ⟨v,hv'⟩ := hv.active
      simpa [← he] using hv.black_mem hv'
    simp [classify,supports,zeroTable,h]
  · intro E
    have hu : supports X (unitTable E) = {E.val} := by
      ext F
      simp [supports,unitTable,eq_comm]
    simp [classify, hu, screen_recognized o hx (mem_powerset.mp E.property) r hr]

variable {R : Type} [LinearOrderedField R]
variable {Ω : Type} [Fintype Ω]

theorem addr_card (X : Finset G) : Fintype.card (Addr X) = 2^X.card := by
  simp [Addr]

theorem sharp_grid (o : Anchor G) (hx : X.Nonempty) (r : Restriction G)
    (hr : AdmitsScreen o X r) (ε : R) (hp : 0 ≤ ε) (hq : 2*ε ≤ 1) :
    let L := classify o X r
    let B := (1-2*ε) * 2^X.card
    (∀ (a : Ω → Complexity.Probes.Tree (Addr X)) (p : Ω → R), (∀ i, 0 ≤ p i) →
      (∑ i, p i) = 1 → (∀ t, error L a p t ≤ ε) →
      B ≤ expected a p (zeroTable _)) ∧
    ∃ (a : Option Bool → Complexity.Probes.Tree (Addr X)) (p : Option Bool → R),
       (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧
       ∀ t, error L a p t = ε ∧ expected a p t = B := by
  dsimp only
  constructor
  · intro a p h1 h2 h3
    simpa [addr_card] using randomized_lower _ (sensitive o hx r hr) a p h1 h2 ε h3
  · simpa [addr_card] using randomized_upper (classify o X r) ε hp hq

end Grid.Recognition

