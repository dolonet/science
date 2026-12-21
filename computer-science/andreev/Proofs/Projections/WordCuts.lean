import WordMonomials
import SliceMix
import SliceParts
import ImageBreak

namespace Andreev.Cuts

open Andreev.Projection

variable {V L W : Type} [Fintype V] [DecidableEq V] [Fintype L] [Fintype W]

/-- A common record fixes the set of prefix indices and permits every exchange. -/
structure WordCuts (R : Type) (w : W → V → L) (j : ℕ) where
  tag : W → R
  part : W → Finset V
  size : ∀ a, (part a).card = j
  share : ∀ a b, tag a = tag b →
    part a = part b ∧ ∃ c, w c = (part a).piecewise (w a) (w b)

theorem word_cuts {K : Type} [Field K] [Fintype K] {k : ℕ}
    (w : W → V → L) (inj : Function.Injective w)
    (proj : PositiveImage K k (words ℝ w)) (j : ℕ) (hj : 0 < j) (high : j ≤ Fintype.card V) :
    Nonempty (WordCuts (Record K k) w j) := by
  classical
  obtain ⟨u,hu,eq⟩ := proj
  let e := Fintype.equivFin K
  have hit (z : W) := (words_support ℝ w inj _).mpr ⟨z,rfl⟩
  rw [← eq] at hit
  choose p hp mon using fun z => (live_iff k u hu _).mp (hit z)
  choose t len using fun z => image_break e u (p z) j hj
    (by rw [mon z, volume_input]; exact high)
  let S (z : W) := through e (t z)
  let f (z : W) := chosen u (p z)
  have both (z : W) : amount (S z) (f z) + amount (S z)ᶜ (f z) = inputExponent (w z) := by
    rw [← mon z]
    exact Finset.sum_add_sum_compl _ _
  choose I card start finish using fun z => slice_parts (w z) _ _ (both z)
  refine ⟨⟨fun z => recordAt e (p z) (t z),I,fun z => (card z).trans (len z),?_⟩⟩
  intro a b same
  have mem := live_exchange e u hu (p a) (p b) (hp a) (hp b) same
  rw [eq] at mem
  obtain ⟨c,hc⟩ := (words_support ℝ w inj _).mp mem
  have mixed : slice (I a) (w a) + slice (I b)ᶜ (w b) = inputExponent (w c) := by
    rw [← start, ← finish]
    exact hc.symm
  have res := slice_mix _ _ _ _ _ mixed
  exact ⟨res.1,c,res.2⟩

#print axioms word_cuts

end Andreev.Cuts
