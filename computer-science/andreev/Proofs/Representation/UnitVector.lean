import TestColumns

namespace Andreev.Bit

/-- Recover each inverse coordinate unit vector by testing every coordinate of
each numbered field element. -/
theorem MatrixTime.unitVector {I : Type*} {A : Type} [Fintype A]
    {x : I → List A} {K F : I → Type} [∀ i, Field (F i)] [∀ i, Field (K i)]
    [∀ i, Algebra (F i) (K i)] {z : ∀ i, Numbering (K i)}
    {f : ∀ i, Numbering (F i)} {h : I → ℕ}
    {e : ∀ i, K i ≃ₗ[F i] (Fin (h i) → F i)}
    (coord : MatrixTime x z (fun i => Numbering.fin (h i)) f (fun i a j => e i a j))
    (prime : FieldTime x f) (sz : SizeTime x z)
    (dim : WordTime x (fun i => marks (h i))) :
    MapTime x (fun i => Numbering.fin (h i)) z (fun i j => (e i).symm (Pi.single j 1)) := by
  have dimension : SizeTime x (fun i => Numbering.fin (h i)) := dim
  refine MapTime.build _ dimension sz ?_
  intro J B _ y s j env hj
  have test : TestTime y (fun t => z (s t))
      (fun t a => ∀ k, e (s t) a k = (Pi.single (j t) 1 : Fin (h (s t)) → F (s t)) k) := by
    refine TestTime.build _ (sz.pull s env) ?_
    intro T C _ w t a base ha
    have old := base.trans (env.reindex t)
    have width := dimension.pull (s ∘ t) old
    refine TestTime.all (count := width) (test := ?_)
    refine TestTime.build _ width ?_
    intro U D _ v u k localEnv hk
    have input := localEnv.trans (old.reindex u)
    have field := prime.pull (s ∘ t ∘ u) input
    have value := (coord.pull (s ∘ t ∘ u) input).apply
      (width.pull u localEnv) field.size (ha.pull u localEnv) hk
    have index := (hj.pull t base).pull u localEnv
    have expected : ValueTime v (fun l => f (s (t (u l))))
        (fun l => (Pi.single (j (t (u l))) 1 : Fin (h (s (t (u l)))) → F (s (t (u l)))) (k l)) := by
      refine ((index.eq hk).cond field.one field.zero).congr (fun _ => rfl) ?_
      intro l
      by_cases same : j (t (u l)) = k l
      · have atIndex : (Pi.single (j (t (u l))) 1 :
            Fin (h (s (t (u l)))) → F (s (t (u l)))) (k l) = 1 := by
          rw [← same, Pi.single_eq_same]
        simp [same, ValueTime, truthBit_iff, atIndex]
      · simp [same, Ne.symm same, ValueTime, truthBit_iff, Pi.single_eq_of_ne]
    exact value.eq expected
  refine test.unique (sz.pull s env) ?_
  intro t a
  constructor
  · intro agrees
    apply (e (s t)).injective
    rw [LinearEquiv.apply_symm_apply]
    exact funext agrees
  · rintro rfl k
    rw [LinearEquiv.apply_symm_apply]

#print axioms MatrixTime.unitVector

end Andreev.Bit
