import GridPrepare
import TimedLines
import TimedGrid
import ChooseScheme

namespace Andreev.Bit

open DG285.Plane Andreev.Lines

theorem FieldTime.buildGrid {I : Type*} {A : Type} [Fintype A] {x : I → List A}
    {K : I → Type} [∀ i, Field (K i)] [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]
    {z : ∀ i, Numbering (K i)} {s k : I → ℕ} (h : FieldTime x z)
    (p m r : I → ℕ) [∀ i, Fact (p i).Prime] (hm : ∀ i, m i ≠ 0) (hr : ∀ i, 2 ≤ r i)
    (card : ∀ i, Fintype.card (K i) = (p i ^ m i) ^ (2*r i))
    (base : WordTime x (fun i => marks (p i ^ m i)))
    (size : WordTime x (fun i => marks (s i))) (cap : WordTime x (fun i => marks (k i)))
    (hs : ∀ i, 2 ≤ s i) (big : ∀ i, 8*(s i-1) < p i ^ m i)
    (low : ∀ i, p i ^ m i * (s i-1) ≤ k i)
    (gap : ∀ i, 2*s i*(p i ^ m i)-(s i)^2+1 ≤ Fintype.card (K i)-k i) :
    ∃ (f : ∀ i, Numbering (GaloisField (p i) (m i)))
      (t : ∀ i, Tower (GaloisField (p i) (m i)) (K i))
      (u : ∀ i, Scheme (GaloisField (p i) (m i)) (s i))
      (g : ∀ i, KeptGrid (t i) (u i) (k i)), GridTime x f z g := by
  obtain ⟨f,t,tw⟩ := h.gridTower p m r hm hr card base
  have order (i : I) := GaloisField.card (p i) (m i) (hm i)
  have room (i : I) : 8*(s i-1) < Fintype.card (GaloisField (p i) (m i)) := by
    rw [order]; exact big i
  obtain ⟨u,sc⟩ := tw.base.gridScheme size hs room
  obtain ⟨g,used,zero⟩ := tw.kept size cap (tw.lines sc) hs room
    (fun i => by rw [order]; exact low i) (fun i => by rw [order]; exact gap i)
  exact ⟨f,t,u,g,tw,sc,cap,used,zero⟩

#print axioms FieldTime.buildGrid

end Andreev.Bit
