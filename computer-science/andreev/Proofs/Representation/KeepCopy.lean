import OwnerTime
import OrbitNum

namespace Andreev.Bit

open Andreev.Network Andreev.Routing

variable {V E D K : Type} [Fintype V] [Fintype E] [Field K] [DecidableEq K]
  {c : K} {U R : V → Finset (Option K)} {M : E → Finset (Option K)}
  {H : Graph V E D} {B : ℕ} {f : E ↪ Option K}

theorem keepCopy (bound : Covered c B R M) (reg : Regions LEnd (REnd c) U)
    (allowed : ∀ w a, a ∈ U w → a ∈ R w ∨ ∃ b, a ∈ M b)
    (cross : ∀ j, f j ∈ M j ∧ Crosses H LEnd (REnd c) U j (f j)) :
    let F := kept U f
    0 < F.card ∧ F.card ≤ Fintype.card (Port E) * (2 * B) ∧ (∀ i ∈ F, Good c i) ∧
    ∃ C : CopyMap H (trimLeft F (orb 1) (orb c)) (trimRight F (orb 1) (orb c)),
      (∀ j, (C.place j).val = f j) ∧
      (∀ b w, AtVertex LEnd (REnd c) (U w) (Sum.map Subtype.val Subtype.val b) ↔
        w = C.owner b) := by
  obtain ⟨G,sz,good,rows,mid⟩ := bound
  have sub : kept U f ⊆ G := by
    intro i hi
    rcases (mem_kept U f i).mp hi with ⟨w,hw⟩ | ⟨j,rfl⟩
    · rcases allowed w i hw with h | ⟨j,h⟩
      · exact rows w h
      · exact mid j h
    · exact mid j (cross j).1
  refine ⟨Finset.card_pos.mpr ⟨f H.anchor,(mem_kept U f _).mpr (Or.inr ⟨_,rfl⟩)⟩,
    (Finset.card_le_card sub).trans sz,fun a ha => good a (sub ha),?_⟩
  exact explicit_region_copy (orb 1) (orb c) U f (kept U f) reg (fun j => (cross j).2)
    (mem_kept U f)

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {W : I → Type} {e : ∀ i, Numbering (W i)} {S : ∀ i, Finset (W i)}

theorem TestTime.valTable (h : TestTime x e (fun i a => a ∈ S i)) (n : SizeTime x e) :
    MapTime x (fun i => (e i).subtype (fun a => a ∈ S i)) e (fun _ a => a.val) := by
  refine MapTime.build _ (h.sizeSubtype n) n ?_
  intro J B _ y s a env arg
  exact (h.pull s env).subtypeVal (n.pull s env) arg

#print axioms keepCopy
#print axioms TestTime.valTable

end Andreev.Bit
