import GridValueTime
import LineNodesTime
import GridEvalTime

namespace Andreev.Bit

open DG285.Plane DG285.Grid Polynomial

theorem TowerTime.componentsTime {I : Type*} {A : Type} [Fintype A] {x : I → List A}
    {F K : I → Type} [∀ i, Field (F i)] [∀ i, Fintype (F i)] [∀ i, Field (K i)]
    {f : ∀ i, Numbering (F i)} {z : ∀ i, Numbering (K i)} {t : ∀ i, Tower (F i) (K i)}
    {n s : I → ℕ} {u : ∀ i, Scheme (F i) (s i)} {c : ∀ i, Circuit (n i) (s i)}
    {b : ∀ i, Fin (n i) → Bool} (h : TowerTime x f z t)
    (sc : SchemeTime x f u) (gate : GridCircuitTime x c)
    (bits : WordTime x (fun i => List.ofFn (b i)))
    {U V : ∀ i, Polynomial (K i)}
    (smallU : ∀ i, (U i).natDegree < Fintype.card (Fin (s i) × F i))
    (smallV : ∀ i, (V i).natDegree < Fintype.card (Fin (s i) × F i))
    (row : ∀ i (j : Fin (s i) × F i), (U i).eval ((t i).pt ((u i).A j.1) j.2) =
      (t i).emb ((u i).bit ((layout (c i) (b i)).row j.1)))
    (col : ∀ i (j : Fin (s i) × F i), (V i).eval ((t i).pt j.2 ((u i).B j.1)) =
      (t i).emb ((u i).enc ((layout (c i) (b i)).record j.1))) :
    MapTime x z z (fun i a => (U i).eval a) ∧ MapTime x z z (fun i a => (V i).eval a) := by
  classical
  have count := (SizeTime.fin sc.size).prod h.base
  obtain ⟨left,right,injA,injB⟩ := h.lineNodes sc
  obtain ⟨v,w⟩ := h.lineValues (b := b) sc gate bits
  constructor
  · apply h.field.gridEval (p := U) count left injA smallU
    simp only [row]
    exact v
  · apply h.field.gridEval (p := V) count right injB smallV
    simp only [col]
    exact w

#print axioms TowerTime.componentsTime

end Andreev.Bit
