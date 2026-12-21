import GridNodesTime
import GridMatrixTime
import GridRetain
import UnionTime
import SelectZeros

namespace Andreev.Bit

open DG285.Plane Andreev.Lines

theorem TowerTime.kept {I : Type*} {A : Type} [Fintype A] {x : I → List A}
    {F K : I → Type} [∀ i, Field (F i)] [∀ i, Fintype (F i)] [∀ i, Field (K i)]
    [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]
    {f : ∀ i, Numbering (F i)} {z : ∀ i, Numbering (K i)} {t : ∀ i, Tower (F i) (K i)}
    {s k : I → ℕ} {u : ∀ i, Scheme (F i) (s i)}
    (h : TowerTime x f z t) (size : WordTime x (fun i => marks (s i)))
    (cap : WordTime x (fun i => marks (k i)))
    (lines : TestTime x z (fun i a => a ∈ selectedLines (t i) (u i)))
    (hs : ∀ i, 2 ≤ s i) (big : ∀ i, 8*(s i-1) < Fintype.card (F i))
    (low : ∀ i, Fintype.card (F i)*(s i-1) ≤ k i)
    (gap : ∀ i, 2*s i*Fintype.card (F i)-(s i)^2+1 ≤ Fintype.card (K i)-k i) :
    ∃ g : ∀ i, KeptGrid (t i) (u i) (k i), TestTime x z (fun i a => a ∈ (g i).U) ∧
      TestTime x z (fun i a => a ∈ (g i).Z) := by
  let m (i : I) := D (F i) (s i) + 1
  have count : WordTime x (fun i => marks (m i)) :=
    (h.base.order.mul (size.sub (WordTime.fixed x (marks 1)))).add (WordTime.fixed x (marks 1))
  have budget (i : I) :=
    grid_budget (hs i) (big i) (card_selectedLines (t i) (u i)) (low i) (gap i)
  obtain ⟨a,nodes,inj,hit⟩ :=
    lines.gridNodes h.field.size count (fun i => (budget i).1)
  obtain ⟨n,b,length,time,ind,span⟩ := h.extraRows (SizeTime.fin count) nodes
  have keep := time.retain (SizeTime.fin length) h.field.size lines
  have both (i : I) := grid_union (t i) (u i) (a i) (inj i) (Fintype.card_fin _)
    (hit i) (b i) (ind i) (span i)
  obtain ⟨Z,zeros,disj,card⟩ := keep.selectZeros h.field.size cap count
    (fun i => Nat.succ_le_succ (low i)) (fun i => by
      have lim := (budget i).2.1
      have le := (both i).2
      have lo := low i
      dsimp only [m, D] at *
      omega)
  refine ⟨fun i => ⟨_,Z i,(both i).1,disj i,?_⟩,keep,zeros⟩
  have eq := card i
  dsimp only [m] at eq
  omega

#print axioms TowerTime.kept

end Andreev.Bit
