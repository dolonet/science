import ProductNumber
import SumNumber
import SearchNumber
import TableCost

namespace Andreev.Bit

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {V J K : I → Type} {e : ∀ i, Numbering (V i)} {f : ∀ i, Numbering (J i)}
  {g : ∀ i, Numbering (K i)}

theorem TestTime.joinRight (p : ∀ i, V i × (J i ⊕ K i) → Prop)
    (xs : SizeTime x e) (ys : SizeTime x f) (zs : SizeTime x g)
    (left : TestTime x (fun i => (e i).prod (f i)) (fun i t => p i (t.1,.inl t.2)))
    (right : TestTime x (fun i => (e i).prod (g i)) (fun i t => p i (t.1,.inr t.2))) :
    TestTime x (fun i => (e i).prod ((f i).sum (g i))) p := by
  refine TestTime.build _ (xs.prod (ys.sum zs)) ?_
  intro U C _ y s a env arg
  have wh := (ys.sum zs).pull s env
  have first := arg.fst wh
  refine (arg.snd wh).sumCases (ys.pull s env) ?_ ?_
  · intro l
    let L := (u : U) × {b : J (s u) // (a u).2 = Sum.inl b}
    let r (j : L) := s j.1
    have old := env.reindex (Sigma.fst : L → U)
    have test := (left.pull r old).apply
      ((first.pull (Sigma.fst : L → U) (WordTime.self _)).pair l (ys.pull r old))
    exact test.congr (fun _ => rfl) (fun j => by simp only [r, ← j.2.property])
  · intro l
    let L := (u : U) × {b : K (s u) // (a u).2 = Sum.inr b}
    let r (j : L) := s j.1
    have old := env.reindex (Sigma.fst : L → U)
    have test := (right.pull r old).apply
      ((first.pull (Sigma.fst : L → U) (WordTime.self _)).pair l (zs.pull r old))
    exact test.congr (fun _ => rfl) (fun j => by simp only [r, ← j.2.property])

#print axioms TestTime.joinRight

end Andreev.Bit
