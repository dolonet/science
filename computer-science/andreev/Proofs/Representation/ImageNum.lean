import SegmentTime
import GrowTime
import GrowStop
import DistinctTime

namespace Andreev.Bit

variable {V₀ W₀ : Type} [DecidableEq W₀] {S₀ : Finset V₀} {f₀ : V₀ → W₀}

private def imageValue (a : ↥S₀) : ↥(S₀.image f₀) :=
  ⟨f₀ a.val, Finset.mem_image_of_mem _ a.property⟩

private noncomputable def imageEquiv (e : Numbering ↥S₀) :
    {a // e.novel (fun v => f₀ v.val) a} ≃ ↥(S₀.image f₀) :=
  Equiv.ofBijective (fun a => imageValue a.val) (by
    constructor
    · intro a b hab
      exact e.novel_injective (fun v => f₀ v.val) (congrArg Subtype.val hab)
    · intro b
      let p (v : ↥S₀) := f₀ v.val = b.val
      have hex : ∃ v, p v := by
        obtain ⟨v, hv, hfv⟩ := Finset.mem_image.mp b.property
        exact ⟨⟨v, hv⟩, hfv⟩
      let a := e.first p hex
      have hit : p a := e.first_spec p hex
      have novel : e.novel (fun v => f₀ v.val) a := by
        intro u earlier same
        have prior : p u := same.trans hit
        exact (not_lt_of_ge (e.first_min p hex prior)) earlier
      exact ⟨⟨a, novel⟩, Subtype.ext hit⟩)

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {V W : I → Type} [∀ i, DecidableEq (W i)]
  {S : ∀ i, Finset (V i)} {f : ∀ i, V i → W i}
  {e : ∀ i, Numbering ↥(S i)}

/-- Number the image in order of first occurrence and tabulate both the image
map and the map that recovers each image value's first representative. -/
theorem SizeTime.imageNumber (n : SizeTime x e)
    (h : TestTime x (fun i => (e i).prod (e i))
      (fun i p => f i p.1.val = f i p.2.val)) :
    ∃ (d : ∀ i, Numbering ↥((S i).image (f i)))
      (r : ∀ i, ↥((S i).image (f i)) → ↥(S i)),
      SizeTime x d ∧
      MapTime x e d (fun i a => ⟨f i a.val, Finset.mem_image_of_mem _ a.property⟩) ∧
      MapTime x d e r ∧ ∀ i b, f i (r i b).val = b.val := by
  let novel (i : I) := (e i).novel (fun v => f i v.val)
  let firsts (i : I) := (e i).subtype (novel i)
  let bij (i : I) := imageEquiv (f₀ := f i) (e i)
  let d (i : I) := Numbering.ofEquiv ((firsts i).elem.trans (bij i))
  let r (i : I) (b : ↥((S i).image (f i))) := ((bij i).symm b).val
  have t : TestTime x e novel := h.novel n
  have sizeFirsts : SizeTime x firsts := t.sizeSubtype n
  have sizeImage : SizeTime x d := sizeFirsts
  have rep (i : I) (b : ↥((S i).image (f i))) : f i (r i b).val = b.val :=
    congrArg Subtype.val ((bij i).apply_symm_apply b)
  refine ⟨d, r, sizeImage, ?_, ?_, rep⟩
  · refine MapTime.build _ n sizeImage ?_
    intro J B _ y s a env arg
    let p (j : J) (b : {v // novel (s j) v}) := f (s j) b.val.val = f (s j) (a j).val
    let target (j : J) : ↥((S (s j)).image (f (s j))) := imageValue (f₀ := f (s j)) (a j)
    let witness (j : J) := (bij (s j)).symm (target j)
    have test : TestTime y (fun j => firsts (s j)) p := by
      refine TestTime.build _ (sizeFirsts.pull s env) ?_
      intro K C _ z u b env' hb
      have orig := env'.trans (env.reindex u)
      have bound := n.pull (s ∘ u) orig
      have probe := (t.pull (s ∘ u) orig).subtypeVal bound hb
      exact (h.pull (s ∘ u) orig).apply (probe.pair (arg.pull u env') bound)
    have found : ValueTime y (fun j => firsts (s j)) witness := by
      refine test.unique (sizeFirsts.pull s env) ?_
      intro j b
      change f (s j) b.val.val = (target j).val ↔ b = witness j
      rw [← rep (s j) (target j)]
      constructor
      · exact fun hb => (e (s j)).novel_injective (fun v => f (s j) v.val) hb
      · rintro rfl
        rfl
    exact found
  · refine MapTime.build r sizeImage n ?_
    intro J B _ y s b env arg
    have probe : ValueTime y (fun j => firsts (s j)) (fun j => (bij (s j)).symm (b j)) :=
      arg
    exact (t.pull s env).subtypeVal (n.pull s env) probe

#print axioms SizeTime.imageNumber

end Andreev.Bit
