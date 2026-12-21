import GridEntry
import GridCross

namespace Andreev.Bit

open DG285.Grid DG285.Plane

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {F K : I → Type} [∀ i, Field (F i)] [∀ i, Fintype (F i)] [∀ i, Field (K i)]
  {f : ∀ i, Numbering (F i)} {z : ∀ i, Numbering (K i)} {t : ∀ i, Tower (F i) (K i)}
  {n s : I → ℕ} {u : ∀ i, Scheme (F i) (s i)} {c : ∀ i, Circuit (n i) (s i)}

theorem SchemeTime.gridPair (h : SchemeTime x f u) (base : SizeTime x f)
    (g : GridCircuitTime x c) {a b l v : ∀ i, F i}
    (ha : ValueTime x f a) (hb : ValueTime x f b) (hl : ValueTime x f l) (hv : ValueTime x f v) :
    WordTime x (fun i => [truthBit (PairTest (u i) (c i) (a i) (b i) (l i) (v i))]) := by
  have e := h.gridEntry base g ha hb hl hv
  have d := h.gridCross base g ha hb hl hv
  simpa only [PairTest,and_assoc] using e.truthAnd d

theorem TowerTime.lists (h : TowerTime x f z t) (sc : SchemeTime x f u)
    (g : GridCircuitTime x c) {a b : ∀ i, K i}
    (ha : ValueTime x z a) (hb : ValueTime x z b) :
    WordTime x (fun i => [truthBit (b i ∈ DG285.Plane.lists (t i) (u i) (c i) (a i))]) := by
  let axis := fun i => (f i).prod (f i)
  have size := h.base.prod h.base
  have test : TestTime x (fun i => (axis i).prod (axis i))
      (fun i p => a i = (t i).pt p.1.1 p.1.2 ∧ b i = (t i).pair p.2.1 p.2.2 ∧
        PairTest (u i) (c i) p.1.1 p.1.2 p.2.1 p.2.2) := by
    refine TestTime.build _ (size.prod size) ?_
    intro J B _ y r p env arg
    have tw := h.pull r env
    have left := arg.fst (size.pull r env)
    have right := arg.snd (size.pull r env)
    have wa := left.fst tw.base
    have wb := left.snd tw.base
    have wl := right.fst tw.base
    have wv := right.snd tw.base
    have pass := (sc.pull r env).gridPair tw.base (g.pull r env) wa wb wl wv
    exact ((ha.pull r env).eq (tw.pt wa wb)).truthAnd
      (((hb.pull r env).eq (tw.pair wl wv)).truthAnd pass)
  simpa only [Prod.exists, DG285.Plane.lists, Set.mem_setOf_eq] using test.any (size.prod size)

#print axioms SchemeTime.gridPair
#print axioms TowerTime.lists

end Andreev.Bit
