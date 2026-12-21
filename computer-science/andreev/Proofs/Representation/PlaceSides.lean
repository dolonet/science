import PlacementData

namespace Andreev.Bit

open Andreev.Network Andreev.Comparison Andreev.CubicFiber Andreev.Routing

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {V E D K : I → Type} [∀ i, Fintype (E i)] [∀ i, Fintype (K i)]
  [∀ i, Field (K i)] [∀ i, DecidableEq (K i)]
  {v : ∀ i, Numbering (V i)} {e : ∀ i, Numbering (E i)}
  {z : ∀ i, Numbering (K i)} {H : ∀ i, Graph (V i) (E i) (D i)}
  {c : ∀ i, K i} {B k : I → ℕ}
  {p : ∀ i, Retained (H i) (c i) (B i)}

theorem RetainTime.placed (time : RetainTime x v e z p) (field : FieldTime x z)
    (hc : ValueTime x z c) (nz : ∀ i, c i ≠ 0)
    (scale : ∀ i, 6 * (p i).F.card ≤ k i ∧
      (200 : ℝ) * (↑(6 * (p i).F.card : ℕ) : ℝ) ≤ Real.sqrt (Fintype.card (K i))) :
    ∃ g : ∀ i, PlacedGraph (H i) (K i) (k i), PlacementTime x v e z g ∧
      ∀ i, Fintype.card (g i).T ≤ Fintype.card (Port (E i)) * (2 * B i) := by
  obtain ⟨y,hy,good⟩ := time.finiteAddr field
  have sm (i : I) : (100 : ℝ) * (↑(3 * (p i).F.card : ℕ) : ℝ) ≤
      Real.sqrt (Fintype.card (K i)) := by
    have h := (scale i).2
    push_cast at h ⊢
    linarith
  choose L lp la lx lc ld using fun i => explicit_orbit_side (one_ne_zero : (1 : K i) ≠ 0)
    (p i).F (y i) (fun a => (good i a).1) (fun a =>
      ⟨(good i a).2.1,(good i a).2.2.1,(good i a).2.2.2.2.1⟩) (p i).pos (sm i)
    (p i).repL (p i).eqL
  choose R rp ra rx rc rd using fun i => explicit_orbit_side (nz i)
    (p i).F (y i) (fun a => (good i a).1) (fun a =>
      ⟨(good i a).2.1,(good i a).2.2.2.1,(good i a).2.2.2.2.2⟩) (p i).pos (sm i)
    (p i).repR (p i).eqR
  choose C place owner using fun i => (p i).rewire (lp i) (rp i)
  let g (i : I) : PlacedGraph (H i) (K i) (k i) := {
    Y := ↥((p i).F.image (orb 1))
    Z := ↥((p i).F.image (orb (c i)))
    T := ↥(p i).F
    y := (p i).left
    z := (p i).right
    t := (p i).rows
    addr := y i
    left := L i
    right := R i
    copy := C i
    pos := by simpa only [Fintype.card_coe] using (p i).pos
    degL := by rw [ld,Fintype.card_coe]
    degR := by rw [rd,Fintype.card_coe]
    limit := by rw [Fintype.card_coe]; exact (scale i).1
    small := by rw [Fintype.card_coe]; exact (scale i).2 }
  have card : WordTime x (fun i => marks (p i).F.card) := by
    simpa only [Fintype.card_coe] using time.rows.order
  have deg := (WordTime.fixed x (marks 3)).mul card
  have tl : SideTime x z (fun i => (p i).rows) (fun i => (p i).left) L := by
    refine ⟨time.left,?_,?_,?_,?_,?_⟩
    · simpa only [la] using field.one
    · simpa only [lx] using hy.comp time.repL time.left time.rows field.size
    · simpa only [lp] using time.projL
    · simpa only [lc] using card
    · simpa only [ld] using deg
  have tr : SideTime x z (fun i => (p i).rows) (fun i => (p i).right) R := by
    refine ⟨time.right,?_,?_,?_,?_,?_⟩
    · simpa only [ra] using hc
    · simpa only [rx] using hy.comp time.repR time.right time.rows field.size
    · simpa only [rp] using time.projR
    · simpa only [rc] using card
    · simpa only [rd] using deg
  refine ⟨g,⟨time.rows,hy,tl,tr,?_,?_⟩,?_⟩
  · change MapTime x e (fun i => (p i).rows) (fun i a => (C i).place a)
    simpa only [place] using time.place
  · change MapTime x (fun i => (p i).left.sum (p i).right) v (fun i => (C i).owner)
    simpa only [owner] using time.owner
  · intro i
    change Fintype.card ↥(p i).F ≤ _
    rw [Fintype.card_coe]
    exact (p i).bound

#print axioms RetainTime.placed

end Andreev.Bit
