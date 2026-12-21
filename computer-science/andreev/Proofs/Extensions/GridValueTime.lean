import GridRowTime
import GridRecordTime
import TimedGrid

namespace Andreev.Bit

open DG285.Plane DG285.Grid

theorem TowerTime.lineValues {I : Type*} {A : Type} [Fintype A] {x : I → List A}
    {F K : I → Type} [∀ i, Field (F i)] [∀ i, Fintype (F i)] [∀ i, Field (K i)]
    {f : ∀ i, Numbering (F i)} {z : ∀ i, Numbering (K i)} {t : ∀ i, Tower (F i) (K i)}
    {n s : I → ℕ} {u : ∀ i, Scheme (F i) (s i)} {c : ∀ i, Circuit (n i) (s i)}
    {b : ∀ i, Fin (n i) → Bool} (h : TowerTime x f z t)
    (sc : SchemeTime x f u) (gate : GridCircuitTime x c)
    (bits : WordTime x (fun i => List.ofFn (b i))) :
    MapTime x (fun i => (Numbering.fin (s i)).prod (f i)) z
      (fun i e => (t i).emb ((u i).bit ((layout (c i) (b i)).row e.1))) ∧
    MapTime x (fun i => (Numbering.fin (s i)).prod (f i)) z
      (fun i e => (t i).emb ((u i).enc ((layout (c i) (b i)).record e.1))) := by
  have count := (SizeTime.fin sc.size).prod h.base
  constructor
  · refine MapTime.build _ count h.field.size ?_
    intro J B _ y r e env arg
    have tw := h.pull r env
    have val := (gate.pull r env).row (b := fun j => b (r j))
      (env.trans (bits.reindex r)) (arg.fst tw.base)
    exact tw.emb.apply tw.field.size ((sc.pull r env).bitValue val)
  · refine MapTime.build _ count h.field.size ?_
    intro J B _ y r e env arg
    have tw := h.pull r env
    obtain ⟨hl,hr,hv⟩ := (gate.pull r env).record (b := fun j => b (r j))
      (env.trans (bits.reindex r)) (arg.fst tw.base)
    exact tw.emb.apply tw.field.size ((sc.pull r env).recordValue
      (r := fun j => (layout (c (r j)) (b (r j))).record (e j).1) hl hr hv)

#print axioms TowerTime.lineValues

end Andreev.Bit
