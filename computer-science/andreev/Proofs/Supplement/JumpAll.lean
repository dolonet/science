import JumpFilter
import JumpPair
import JumpBuild
import JumpRank

namespace Andreev.Trace.Jump

open Polynomial FiniteDimensional Andreev.CubicFiber

/-- Select the lists once, before imposing any restrictions. Each allowed array
has a full field of lifts at the next cap, including a prime field of lifts
which agree on the actual symbols at every reading row. -/
theorem one_more {K I J T : Type} [Field K] [Fintype K] [Fintype I] [Fintype J]
    [Fintype T] [Nonempty T] {p h u k : ℕ} [Fact p.Prime] [CharP K p]
    [Algebra (ZMod p) K]
    (x : T → K) (hx : Function.Injective x) (l : SideData (I := I) x)
    (r : SideData (I := J) x) (hq : Fintype.card K = p^h) (hu : 0 < u) (huh : u < h) :
    let U := labels (ZMod p) (Fin u → ZMod p) l.i r.i
    let n := finrank (ZMod p) U
    let c := 3 * n + Fintype.card T
    let D := (p-1)*c - 1
    c ≤ p^((h-1)/2) → D ≤ k → h*(D+1) + Fintype.card T + k ≤ Fintype.card K →
    ∃ (d : Core p h D x U) (e : TwoCaps p k x (fun v : ↥U => v.val)),
      finrank (ZMod p) ↥(LinearMap.range (traceTests (p := p) h D d.C d.M)) + n =
          h*(D+1) ∧
      ∀ R : T → (Fin u → ZMod p) → Prop,
        ∃ f : TwoCaps p k x (fun v : {v : ↥U // ∀ t, R t (v.val t)} => v.val.val),
          f.S = constrained e.S x e.read R ∧
          Nat.card (Fit (k+1) f.S) = Fintype.card K * Nat.card (Fit k f.S) ∧
          ∀ v, ∃ j : ZMod p ↪ Fit (k+1) f.S,
            ∀ b t, (j b).val.eval (x t) = (f.low v).val.eval (x t) := by
  intro U n c D hc hd room
  have hcpos : 0 < c := Nat.add_pos_right _ (Fintype.card_pos (α := T))
  have pos := Nat.mul_pos (Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt) hcpos
  have hD : D+1 = (p-1)*c := Nat.sub_add_cancel pos
  obtain ⟨d⟩ := build_core x hx l r hq hu huh hc hD
  obtain ⟨e,_,_,_⟩ := d.both hq hd room
  refine ⟨d,e,d.rank hq,fun R => ?_⟩
  obtain ⟨f,eq⟩ := e.restrict R
  exact ⟨f,eq,f.count,f.identical⟩

#print axioms Andreev.Trace.Jump.one_more

end Andreev.Trace.Jump
