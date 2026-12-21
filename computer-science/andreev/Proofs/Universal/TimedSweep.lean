import TimedCross
import TimedCompensation

namespace Andreev.Bit

open Andreev.Two

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {F K X J : I → Type} [∀ i, Field (F i)] [∀ i, Field (K i)]
  [∀ i, Algebra (F i) (K i)] [∀ i, Fintype (F i)] [∀ i, Fintype (K i)]
  [∀ i, DecidableEq (F i)] [∀ i, DecidableEq (K i)] [∀ i, DecidableEq (X i)]
  [∀ i, Fintype (X i)] [∀ i, Fintype (J i)]
  {f : ∀ i, Numbering (F i)} {k : ∀ i, Numbering (K i)}
  {e : ∀ i, Numbering (X i)} {j : ∀ i, Numbering (J i)}
  {q : ∀ i, SquareField (F i) (K i)} {u : ∀ i, X i ↪ Option (F i)}
  {r : ∀ i, J i → Reflection (F i)} {g : ∀ i, Geometry (q i) (u i) (r i)}
  {α β : ∀ i, K i} {w : ∀ i, X i → J i → F i}

/-- A single algorithm takes the involution index as an extra input. The
outer tabulation uses exactly the solution returned for that index. -/
theorem GeometryTime.sweep (h : GeometryTime x e j f k g)
    (ha : ValueTime x k α) (hm : ∀ i, (q i).σ (α i) ≠ α i)
    (ht : ∀ i, α i + (q i).σ (α i) ≠ 0) (hz : ValueTime x k β)
    (hw : MatrixTime x e j f w) :
    ∃ v : ∀ i, J i × Batch (X i) → F i, MapTime x (fun i => pairNumber (X i) (j i)) f v ∧
      ∀ i b (p : X i × X i), (∑ a, (q i).tr (((q i).σ (β i) + algebraMap (F i) (K i) (v i (b,a))) *
        (g i).crossMatrix (α i) b p a)) = (g i).crossRhs (w i) b p := by
  let T := (i : I) × J i
  let word := fun a : T => x a.1
  let pos := fun a : T => marks ((j a.1).rank a.2).val
  have original := WordTime.fst word pos
  have index : ValueTime (fun a : T => wordPair (word a) (pos a))
      (fun a => j a.1) (fun a => a.2) := WordTime.snd word pos
  have d := h.pull Sigma.fst original
  obtain ⟨sol,time,ok⟩ := d.solveCross (ha.pull Sigma.fst original) (fun a => hm a.1)
    (fun a => ht a.1) (hz.pull Sigma.fst original) (hw.pull Sigma.fst original) index
  refine ⟨fun i p => sol ⟨i,p.1⟩ p.2,?_,fun i b => ok ⟨i,b⟩⟩
  refine MapTime.build _ (h.js.prod h.xs.batch) h.field.base.size ?_
  intro W B _ y s p env hp
  have width := h.xs.batch.pull s env
  let a := fun l : W => (⟨s l,(p l).1⟩ : T)
  have read := time.pull a (env.pair (hp.fst width))
  exact read.apply (h.field.base.size.pull s env) (hp.snd width)

#print axioms GeometryTime.sweep

end Andreev.Bit
