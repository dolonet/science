import GridWeightTime
import TowerTime
import GridDefect
import SelectColumns

namespace Andreev.Bit

open DG285.Plane Andreev.Lines

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {F K T : I → Type} [∀ i, Field (F i)] [∀ i, Fintype (F i)] [∀ i, Field (K i)]
  [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)]
  {f : ∀ i, Numbering (F i)} {z : ∀ i, Numbering (K i)} {t : ∀ i, Tower (F i) (K i)}
  {e : ∀ i, Numbering (T i)} {a : ∀ i, T i → K i}

theorem TowerTime.defects (h : TowerTime x f z t) (sz : SizeTime x e)
    (nodes : MapTime x e z a) :
    MatrixTime x e (fun i => (f i).prod (f i)) z
      (fun i => Matrix.of fun r c => defect (t i).σ (a i) (addr (t i) c) r) := by
  refine MatrixTime.build _ sz (h.base.prod h.base) h.field.size ?_
  intro J B _ w s r c env hr hc
  have g := h.pull s env
  have loc := g.addresses.apply g.field.size hc
  have weight := g.field.gridWeightTime (sz.pull s env) (nodes.pull s env) loc hr
  exact g.field.sub (g.sigma weight) weight

theorem TowerTime.extraRows (h : TowerTime x f z t) (sz : SizeTime x e)
    (nodes : MapTime x e z a) :
    ∃ (n : I → ℕ) (b : ∀ i, Fin (n i) → F i × F i),
      WordTime x (fun i => marks (n i)) ∧
      MapTime x (fun i => Numbering.fin (n i)) z (fun i j => addr (t i) (b i j)) ∧
      (∀ i, LinearIndependent (K i) (fun j => defect (t i).σ (a i) (addr (t i) (b i j)))) ∧
      ∀ i, Submodule.span (K i) (Set.range (fun j => defect (t i).σ (a i) (addr (t i) (b i j)))) =
        Submodule.span (K i) (Set.range (fun c => defect (t i).σ (a i) (addr (t i) c))) := by
  obtain ⟨n,b,count,time,ind,span⟩ :=
    (h.defects sz nodes).selectColumns sz (h.base.prod h.base) h.field
  refine ⟨n,b,count,?_,ind,span⟩
  refine MapTime.build _ count h.field.size ?_
  intro J B _ w s j env hj
  have g := h.pull s env
  exact g.addresses.apply g.field.size ((time.pull s env).apply (g.base.prod g.base) hj)

#print axioms TowerTime.defects
#print axioms TowerTime.extraRows

end Andreev.Bit
