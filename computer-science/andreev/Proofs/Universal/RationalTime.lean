import TwoGeometry
import TakeSubset
import ArmSets
import ImageRows
import RoutePredicate
import WordArith

namespace Andreev.Two

open Andreev.Bit Finset

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {X F : I → Type} [∀ i, Fintype (X i)] [∀ i, Field (F i)]
  [∀ i, Fintype (F i)] [∀ i, DecidableEq (F i)]
  {e : ∀ i, Numbering (X i)} {f : ∀ i, Numbering (F i)}
  {s : ∀ i, X i ↪ F i} {l : I → ℕ}

/-- Pad the sites and choose the rational auxiliary addresses in the complement. -/
theorem rational_time (xs : SizeTime x e) (fs : SizeTime x f)
    (hs : MapTime x e f (fun i a => s i a))
    (time : WordTime x (fun i => marks (l i))) (size : ∀ i, 2 * Fintype.card (X i) ≤ l i)
    (room : ∀ i, 4 * l i ≤ Fintype.card (F i)) :
    ∃ (S : ∀ i, Finset (F i)) (v : ∀ i, Batch (X i) ↪ F i),
      TestTime x f (fun i a => a ∈ S i) ∧
      MapTime x (fun i => Numbering.fin (2 * Fintype.card (X i))) f (fun i a => v i a) ∧
      (∀ i, (S i).card = l i) ∧ (∀ i a, s i a ∈ S i) ∧ ∀ i a, v i a ∉ S i := by
  let sites (i : I) := univ.map (s i)
  have sitesCard (i : I) : (sites i).card = Fintype.card (X i) := by simp [sites]
  have siteTime : TestTime x f (fun i a => a ∈ sites i) := by
    simpa [sites, Finset.map_eq_image] using hs.imageSet xs fs
  have freeTime : TestTime x f (fun i a => a ∈ (sites i)ᶜ) := by
    refine TestTime.build _ fs ?_
    intro J B _ w j a env arg
    simpa only [Finset.mem_compl] using ((siteTime.pull j env).apply arg).truthNot
  have n : WordTime x (fun i => marks (Fintype.card (X i))) := by
    simpa only [SizeTime, Numbering.size_card] using xs
  have paddingRoom (i : I) : l i - Fintype.card (X i) ≤ ((sites i)ᶜ).card := by
    rw [Finset.card_compl, sitesCard]
    have := size i
    have := room i
    omega
  obtain ⟨padding, hp, hsub, hcard⟩ := freeTime.takeSubset fs (time.sub n) paddingRoom
  let S (i : I) := sites i ∪ padding i
  have fullCard (i : I) : (S i).card = l i := by
    have hdis : Disjoint (sites i) (padding i) :=
      Finset.disjoint_left.mpr fun _ ha hb => Finset.mem_compl.mp (hsub i hb) ha
    dsimp only [S]
    rw [Finset.card_union_of_disjoint hdis, sitesCard, hcard]
    have := size i
    omega
  have fullTime : TestTime x f (fun i a => a ∈ S i) := by
    refine TestTime.build _ fs ?_
    intro J B _ w j a env arg
    simpa only [S, Finset.mem_union] using
      ((siteTime.pull j env).apply arg).truthOr ((hp.pull j env).apply arg)
  have outside : TestTime x f (fun i a => a ∈ (S i)ᶜ) := by
    refine TestTime.build _ fs ?_
    intro J B _ w j a env arg
    simpa only [Finset.mem_compl] using ((fullTime.pull j env).apply arg).truthNot
  have batchSize : SizeTime x (fun i => Numbering.fin (2 * Fintype.card (X i))) := by
    change WordTime x (fun i => marks (2 * Fintype.card (X i)))
    simpa only [Nat.two_mul] using n.add n
  have capacity (i : I) : Fintype.card (Batch (X i)) ≤ Fintype.card ↥((S i)ᶜ) := by
    rw [Fintype.card_fin, Fintype.card_coe, Finset.card_compl, fullCard]
    have := size i
    have := room i
    omega
  obtain ⟨w, hw⟩ := batchSize.embed (outside.sizeSubtype fs) capacity
  let v (i : I) := (w i).trans (Function.Embedding.subtype (fun a => a ∈ (S i)ᶜ))
  refine ⟨S, v, fullTime, ?_, fullCard, ?_, fun i a => Finset.mem_compl.mp (w i a).property⟩
  · refine MapTime.build _ batchSize fs ?_
    intro J B _ z j a env arg
    have loc := outside.pull j env
    have base := fs.pull j env
    exact loc.subtypeVal base ((hw.pull j env).apply (loc.sizeSubtype base) arg)
  · intro i a
    exact Finset.mem_union_left _ (Finset.mem_map.mpr ⟨a, Finset.mem_univ _, rfl⟩)

#print axioms Andreev.Two.rational_time

end Andreev.Two
