import FrameTime

namespace Andreev.Bit

universe u

variable {I : Type u} {A B : Type} [Fintype A] [Fintype B] {x : I → List A}
  {s d : I → ℕ} {a : ∀ i, PackPoint (s i) (d i)}

theorem LayoutTime.pointCases (t : LayoutTime x s d)
    (arg : ValueTime x (fun i => pointNumber (s i) (d i)) a)
    (y : ∀ i, PackPoint (s i) (d i) → List B)
    (input : ∀ (J : Type u) (g : J → I) (j : ∀ z, Fin (s (g z))),
      ValueTime (x ∘ g) (fun z => Numbering.fin (s (g z))) j →
      WordTime (x ∘ g) (fun z => y (g z) (.inl (j z))))
    (block : ∀ (J : Type u) (g : J → I) (j : ∀ z, PackSite (d (g z))),
      ValueTime (x ∘ g) (fun z => siteNumber (d (g z))) j →
      WordTime (x ∘ g) (fun z => y (g z) (.inr (.inl (j z)))))
    (check : ∀ (J : Type u) (g : J → I) (j : ∀ z, Fin (s (g z))),
      ValueTime (x ∘ g) (fun z => Numbering.fin (s (g z))) j →
      WordTime (x ∘ g) (fun z => y (g z) (.inr (.inr (j z))))) :
    WordTime x (fun i => y i (a i)) := by
  let L := (i : I) × {b : Fin (s i) // a i = Sum.inl b}
  let J := (i : I) × {b : PackSite (d i) ⊕ Fin (s i) // a i = Sum.inr b}
  let g : J → I := Sigma.fst
  let r (z : J) := z.2.val
  refine ValueTime.sumCases (f := fun i => (siteNumber (d i)).sum (Numbering.fin (s i)))
    (SizeTime.fin t.bound) arg ?_ ?_
  · intro j
    exact (input L Sigma.fst (fun z => z.2.val) j).congr (fun _ => rfl)
      (fun z => congrArg (y z.1) z.2.property.symm)
  · intro u
    let V := (z : J) × {b : PackSite (d (g z)) // r z = Sum.inl b}
    let W := (z : J) × {b : Fin (s (g z)) // r z = Sum.inr b}
    refine ValueTime.sumCases (u := r) (f := fun z => Numbering.fin (s (g z)))
      (t.reindex g).siteSize u ?_ ?_
    · intro j
      refine (block V (fun z => g z.1) (fun z => z.2.val) j).congr (fun _ => rfl) ?_
      intro z
      exact congrArg (y (g z.1)) (z.1.2.property.trans (congrArg Sum.inr z.2.property)).symm
    · intro j
      refine (check W (fun z => g z.1) (fun z => z.2.val) j).congr (fun _ => rfl) ?_
      intro z
      exact congrArg (y (g z.1)) (z.1.2.property.trans (congrArg Sum.inr z.2.property)).symm

#print axioms LayoutTime.pointCases

end Andreev.Bit
