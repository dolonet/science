import MatrixTime

namespace Andreev.Bit

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {R C D K : I → Type} {e : ∀ i, Numbering (R i)} {f : ∀ i, Numbering (C i)}
  {g : ∀ i, Numbering (D i)} {k : ∀ i, Numbering (K i)}

theorem MatrixTime.joinRows {M : ∀ i, Matrix (R i ⊕ D i) (C i) (K i)}
    (rs : SizeTime x e) (ds : SizeTime x g) (cs : SizeTime x f) (ks : SizeTime x k)
    (left : MatrixTime x e f k (fun i a b => M i (.inl a) b))
    (right : MatrixTime x g f k (fun i a b => M i (.inr a) b)) :
    MatrixTime x (fun i => (e i).sum (g i)) f k M := by
  refine MatrixTime.build _ (rs.sum ds) cs ks ?_
  intro T B _ y s a b env ha hb
  refine ValueTime.sumCases (rs.pull s env) ha ?_ ?_
  · intro hv
    let l := fun t : (i : T) × {v : R (s i) // a i = Sum.inl v} => t.1
    let w := s ∘ l
    have old := env.reindex l
    have v := (left.pull w old).apply (cs.pull w old) (ks.pull w old) hv (WordTime.reindex hb l)
    refine v.congr (fun _ => rfl) ?_
    intro t
    simp only [w,l, Function.comp_def, t.2.property]
  · intro hv
    let l := fun t : (i : T) × {v : D (s i) // a i = Sum.inr v} => t.1
    let w := s ∘ l
    have old := env.reindex l
    have v := (right.pull w old).apply (cs.pull w old) (ks.pull w old) hv (WordTime.reindex hb l)
    refine v.congr (fun _ => rfl) ?_
    intro t
    simp only [w,l, Function.comp_def, t.2.property]

theorem MatrixTime.joinCols {M : ∀ i, Matrix (R i) (C i ⊕ D i) (K i)}
    (rs : SizeTime x e) (cs : SizeTime x f) (ds : SizeTime x g) (ks : SizeTime x k)
    (left : MatrixTime x e f k (fun i a b => M i a (.inl b)))
    (right : MatrixTime x e g k (fun i a b => M i a (.inr b))) :
    MatrixTime x e (fun i => (f i).sum (g i)) k M := by
  have tr : MatrixTime x (fun i => (f i).sum (g i)) e k
      (fun i => (M i).transpose) :=
    joinRows cs ds rs ks (left.transpose rs cs ks) (right.transpose rs ds ks)
  exact tr.transpose (cs.sum ds) rs ks

theorem MatrixTime.zero [∀ i, Field (K i)]
    (rs : SizeTime x e) (cs : SizeTime x f) (field : FieldTime x k) :
    MatrixTime x e f k (fun _ _ _ => 0) := by
  refine MatrixTime.build _ rs cs field.size ?_
  intro T B _ y s _ _ env _ _
  exact (field.pull s env).zero

#print axioms MatrixTime.joinRows
#print axioms MatrixTime.joinCols
#print axioms MatrixTime.zero

end Andreev.Bit
