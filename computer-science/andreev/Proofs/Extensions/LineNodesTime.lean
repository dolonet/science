import TimedGrid
import GridListsTime

namespace Andreev.Bit

open DG285.Plane

/-- Both families of line addresses use the line index as their first input. -/
theorem TowerTime.lineNodes {I : Type*} {A : Type} [Fintype A] {x : I → List A}
    {F K : I → Type} [∀ i, Field (F i)] [∀ i, Fintype (F i)] [∀ i, Field (K i)]
    {f : ∀ i, Numbering (F i)} {z : ∀ i, Numbering (K i)} {t : ∀ i, Tower (F i) (K i)}
    {s : I → ℕ} {u : ∀ i, Scheme (F i) (s i)}
    (h : TowerTime x f z t) (sc : SchemeTime x f u) :
    MapTime x (fun i => (Numbering.fin (s i)).prod (f i)) z
      (fun i p => (t i).pt ((u i).A p.1) p.2) ∧
    MapTime x (fun i => (Numbering.fin (s i)).prod (f i)) z
      (fun i p => (t i).pt p.2 ((u i).B p.1)) ∧
    (∀ i, Function.Injective (fun p : Fin (s i) × F i => (t i).pt ((u i).A p.1) p.2)) ∧
    (∀ i, Function.Injective (fun p : Fin (s i) × F i => (t i).pt p.2 ((u i).B p.1))) := by
  have count := SizeTime.fin sc.size
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine MapTime.build _ (count.prod h.base) h.field.size ?_
    intro J B _ y r p env arg
    have g := h.pull r env
    exact g.pt ((sc.left.pull r env).apply g.base (arg.fst g.base)) (arg.snd g.base)
  · refine MapTime.build _ (count.prod h.base) h.field.size ?_
    intro J B _ y r p env arg
    have g := h.pull r env
    exact g.pt (arg.snd g.base) ((sc.right.pull r env).apply g.base (arg.fst g.base))
  · intro i p q e
    have coords : ((u i).A p.1, p.2) = ((u i).A q.1, q.2) := (t i).pt_inj e
    have free : p.2 = q.2 := congrArg (fun w : F i × F i => w.2) coords
    exact Prod.ext ((u i).A.injective (congrArg (fun w : F i × F i => w.1) coords)) free
  · intro i p q e
    have coords : (p.2, (u i).B p.1) = (q.2, (u i).B q.1) := (t i).pt_inj e
    have free : p.2 = q.2 := congrArg (fun w : F i × F i => w.1) coords
    exact Prod.ext ((u i).B.injective (congrArg (fun w : F i × F i => w.2) coords)) free

#print axioms Andreev.Bit.TowerTime.lineNodes

end Andreev.Bit
