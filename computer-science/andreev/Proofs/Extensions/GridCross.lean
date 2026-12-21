import GridCellTime
import TimedGrid

namespace Andreev.Bit

open DG285.Grid DG285.Plane

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {F : I → Type} {f : ∀ i, Numbering (F i)} {n s : I → ℕ} {u : ∀ i, Scheme (F i) (s i)}
  {c : ∀ i, Circuit (n i) (s i)} {a b l v : ∀ i, F i}

theorem SchemeTime.gridCross (h : SchemeTime x f u) (base : SizeTime x f) (g : GridCircuitTime x c)
    (ha : ValueTime x f a) (hb : ValueTime x f b) (hl : ValueTime x f l) (hv : ValueTime x f v) :
    WordTime x (fun i => [truthBit (∀ e j, a i = (u i).A e → b i = (u i).B j →
      ∀ w r, l i = (u i).bit w → v i = (u i).enc r →
      (e = j → Legal ((c i).node j) r ∧ w = r.result) ∧
      Compare j e w r ((c i).node j) ∧
      (e = (c i).output → j = (c i).outputColumn → w = true))]) := by
  letI : Finite Record := Finite.of_injective _ recordEquiv.injective
  have count := SizeTime.fin h.size
  have cross : TestTime x (fun i => (Numbering.fin (s i)).prod (Numbering.fin (s i)))
      (fun i p => a i = (u i).A p.1 → b i = (u i).B p.2 →
        ∀ w r, l i = (u i).bit w → v i = (u i).enc r →
        (p.1 = p.2 → Legal ((c i).node p.2) r ∧ w = r.result) ∧
        Compare p.2 p.1 w r ((c i).node p.2) ∧
        (p.1 = (c i).output → p.2 = (c i).outputColumn → w = true)) := by
    refine TestTime.build _ (count.prod count) ?_
    intro J B _ y reindex p env arg
    have scheme := h.pull reindex env
    have width := count.pull reindex env
    have fieldWidth := base.pull reindex env
    have row := arg.fst width
    have col := arg.snd width
    have rowTest := (ha.pull reindex env).eq (scheme.left.apply fieldWidth row)
    have colTest := (hb.pull reindex env).eq (scheme.right.apply fieldWidth col)
    refine rowTest.truthImplies (colTest.truthImplies (WordTime.allFixed fun w =>
      WordTime.allFixed fun r => ?_))
    exact ((hl.pull reindex env).eq (scheme.bit w)).truthImplies
      (((hv.pull reindex env).eq (scheme.record r)).truthImplies
        ((g.pull reindex env).cell row col w r))
  refine (cross.all (count.prod count)).congr (fun _ => rfl) ?_
  intro i
  simp only [Prod.forall]

#print axioms Andreev.Bit.SchemeTime.gridCross

end Andreev.Bit
