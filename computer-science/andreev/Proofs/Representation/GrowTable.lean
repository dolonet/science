import GraphTime
import AtTime

namespace Andreev.Bit

open Andreev.Network
open Andreev.Routing (CanGrow Crosses LEnd REnd)

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {V E D K : I → Type} [∀ i, Field (K i)] [∀ i, DecidableEq (K i)]
  {v : ∀ i, Numbering (V i)} {e : ∀ i, Numbering (E i)}
  {d : ∀ i, Numbering (D i)} {z : ∀ i, Numbering (K i)}
  {H : ∀ i, Graph (V i) (E i) (D i)} {c : ∀ i, K i}
  {U : ∀ i, V i → Finset (Option (K i))}
  {M : ∀ i, E i → Finset (Option (K i))}

/-- Tabulate the legal one-address extensions of the current regions. -/
theorem GraphTime.growTest (h : GraphTime x v e d H) (field : FieldTime x z)
    (hc : ValueTime x z c) (nz : ∀ i, c i ≠ 0)
    (hu : TestTime x (fun i => (v i).prod (z i).option) (fun i p => p.2 ∈ U i p.1))
    (hm : TestTime x (fun i => (e i).prod (z i).option) (fun i p => p.2 ∈ M i p.1)) :
    TestTime x (fun i => (e i).prod (z i).option)
      (fun i => CanGrow (H i) LEnd (REnd (c i)) (U i) (M i)) := by
  refine TestTime.build _ (h.edges.prod field.size.option) ?_
  intro J B _ y s p env arg
  have fld := field.pull s env
  have width := fld.size.option
  have edge := arg.fst width
  have addr := arg.snd width
  have src := (h.src.pull s env).apply (h.verts.pull s env) edge
  have dst := (h.dst.pull s env).apply (h.verts.pull s env) edge
  have regions := hu.pull s env
  have scale := hc.pull s env
  have nonzero (j : J) : c (s j) ≠ 0 := nz (s j)
  have leftSrc := fld.atLeft scale nonzero regions src addr
  have rightSrc := fld.atRight scale nonzero regions src addr
  have leftDst := fld.atLeft scale nonzero regions dst addr
  have rightDst := fld.atRight scale nonzero regions dst addr
  have inEdge := (hm.pull s env).apply arg
  have inSrc := regions.apply (src.pair addr width)
  exact inEdge.truthAnd (inSrc.truthNot.truthAnd
    ((leftSrc.truthOr rightSrc).truthAnd (leftDst.truthNot.truthAnd rightDst.truthNot)))

/-- Tabulate segment addresses with endpoints in the two incident regions. -/
theorem GraphTime.crossTest (h : GraphTime x v e d H) (field : FieldTime x z)
    (hc : ValueTime x z c) (nz : ∀ i, c i ≠ 0)
    (hu : TestTime x (fun i => (v i).prod (z i).option) (fun i p => p.2 ∈ U i p.1))
    (hm : TestTime x (fun i => (e i).prod (z i).option) (fun i p => p.2 ∈ M i p.1)) :
    TestTime x (fun i => (e i).prod (z i).option)
      (fun i p => p.2 ∈ M i p.1 ∧ Crosses (H i) LEnd (REnd (c i)) (U i) p.1 p.2) := by
  refine TestTime.build _ (h.edges.prod field.size.option) ?_
  intro J B _ y s p env arg
  have fld := field.pull s env
  have width := fld.size.option
  have edge := arg.fst width
  have addr := arg.snd width
  have src := (h.src.pull s env).apply (h.verts.pull s env) edge
  have dst := (h.dst.pull s env).apply (h.verts.pull s env) edge
  have regions := hu.pull s env
  have scale := hc.pull s env
  have nonzero (j : J) : c (s j) ≠ 0 := nz (s j)
  have leftSrc := fld.atLeft scale nonzero regions src addr
  have rightSrc := fld.atRight scale nonzero regions src addr
  have leftDst := fld.atLeft scale nonzero regions dst addr
  have rightDst := fld.atRight scale nonzero regions dst addr
  have inEdge := (hm.pull s env).apply arg
  exact inEdge.truthAnd ((leftSrc.truthAnd rightDst).truthOr (leftDst.truthAnd rightSrc))

#print axioms GraphTime.growTest
#print axioms GraphTime.crossTest

end Andreev.Bit
