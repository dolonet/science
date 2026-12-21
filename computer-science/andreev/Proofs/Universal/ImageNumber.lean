import FilterTime

namespace Andreev.Bit

/-- Number the source by its image ranks. The image test supplies the computation. -/
theorem TestTime.numberImage {I : Type*} {A : Type} [Fintype A] {x : I → List A}
    {F K : I → Type} {k : ∀ i, Numbering (K i)} {a : ∀ i, F i → K i}
    (h : TestTime x k (fun i y => ∃ v, a i v = y)) (ks : SizeTime x k)
    (inj : ∀ i, Function.Injective (a i)) :
    ∃ f : ∀ i, Numbering (F i), SizeTime x f ∧ MapTime x f k a := by
  let imageNumber := fun i => (k i).subtype (fun y => ∃ v, a i v = y)
  let intoImage (i : I) (v : F i) : {y // ∃ w, a i w = y} := ⟨a i v, v, rfl⟩
  let imageEquiv (i : I) := Equiv.ofBijective (intoImage i) (by
    constructor
    · intro v w eq
      exact inj i (congrArg Subtype.val eq)
    · rintro ⟨y, v, rfl⟩
      exact ⟨v, rfl⟩)
  let f (i : I) : Numbering (F i) :=
    Numbering.ofEquiv ((imageNumber i).elem.trans (imageEquiv i).symm)
  have fs : SizeTime x f := h.sizeSubtype ks
  refine ⟨f, fs, MapTime.build a fs ks ?_⟩
  intro J B _ y s v env arg
  apply (h.pull s env).subtypeVal (ks.pull s env)
    (v := fun j => intoImage (s j) (v j))
  exact arg

end Andreev.Bit

#print axioms Andreev.Bit.TestTime.numberImage
