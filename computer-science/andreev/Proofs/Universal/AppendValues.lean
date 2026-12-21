import MatrixTime

namespace Andreev.Bit

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {R D K : I → Type} {e : ∀ i, Numbering (R i)} {g : ∀ i, Numbering (D i)}
  {k : ∀ i, Numbering (K i)}

theorem MapTime.joinRows {M : ∀ i, R i ⊕ D i → K i}
    (rs : SizeTime x e) (ds : SizeTime x g) (ks : SizeTime x k)
    (left : MapTime x e k (fun i a => M i (.inl a)))
    (right : MapTime x g k (fun i a => M i (.inr a))) :
    MapTime x (fun i => (e i).sum (g i)) k M := by
  refine MapTime.build _ (rs.sum ds) ks ?_
  intro T B _ y s a env ha
  refine ValueTime.sumCases (rs.pull s env) ha ?_ ?_
  · intro hv
    let l := fun t : (i : T) × {v : R (s i) // a i = Sum.inl v} => t.1
    let w := s ∘ l
    have old := env.reindex l
    have v := (left.pull w old).apply (ks.pull w old) hv
    refine v.congr (fun _ => rfl) ?_
    intro t
    simp only [w,l, Function.comp_def, t.2.property]
  · intro hv
    let l := fun t : (i : T) × {v : D (s i) // a i = Sum.inr v} => t.1
    let w := s ∘ l
    have old := env.reindex l
    have v := (right.pull w old).apply (ks.pull w old) hv
    refine v.congr (fun _ => rfl) ?_
    intro t
    simp only [w,l, Function.comp_def, t.2.property]

theorem MapTime.zeroRows [∀ i, Field (K i)] (rs : SizeTime x e) (field : FieldTime x k) :
    MapTime x e k (fun _ _ => 0) := by
  refine MapTime.build _ rs field.size ?_
  intro T B _ y s _ env _
  exact (field.pull s env).zero

#print axioms MapTime.joinRows
#print axioms MapTime.zeroRows

end Andreev.Bit
