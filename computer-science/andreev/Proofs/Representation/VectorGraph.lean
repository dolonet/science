import VectorCopy
import PinColors

namespace Andreev.Trace

open Andreev.Comparison Andreev.Network Andreev.Projection DG29.NW Polynomial

variable {K V E T L J Y : Type} [Field K] [Fintype K] [AddCommGroup Y]
variable {n k : ℕ} {H : Graph V E (Fin n)} {l : T → L} {r : T → J}

/-- A readable polynomial table for vector labels represents the original three-color graph. -/
theorem vector_graph (F : Type) [Field F] [Module F Y] (enc : ZMod 3 ↪ Y)
    (M : CopyMap (pinGraph H) (tail l J) (head L r)) (x : T → K) (hx : Function.Injective x)
    (S : K → Set K) (read : T → K → Y)
    (e : ↥(labels F Y l r) ≃ {P : K[X] // P.natDegree ≤ k ∧ ∀ z, P.eval z ∈ S z})
    (hr : ∀ a t, read t ((e a).val.eval (x t)) = a.val t) : Represented H K k := by
  classical
  obtain ⟨colors, hcolors⟩ := pin_colors H enc
  obtain ⟨copies, hcopies⟩ := vector_copy F M (pinTest H enc)
  let test := rowTest M (pinTest H enc)
  let marked (z y : K) : Prop := y ∈ S z ∧ ∀ t, x t = z → test t (read t y)
  let dataRow : Fin n ↪ T := (pinGraph H).data.trans M.place
  let addr : Fin n ↪ K := dataRow.trans ⟨x, hx⟩
  let hit (i : Fin n) (y : K) : Bool := decide (read (dataRow i) y ≠ 0)
  let lists : LabeledLists addr marked := {
    symbols := fun i b => Finset.univ.filter fun y => marked (addr i) y ∧ hit i y = b
    partition := by
      intro i y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      cases hit i y <;> simp
    disjoint := by
      intro i
      apply Finset.disjoint_left.mpr
      intro y hfalse htrue
      exact Bool.false_ne_true
        ((Finset.mem_filter.mp hfalse).2.2.symm.trans (Finset.mem_filter.mp htrue).2.2) }
  let passes (P : K[X]) : Prop := ∀ t, test t (read t (P.eval (x t)))
  let restrict := Equiv.subtypeEquiv (p := fun a => ∀ t, test t (a.val t))
    (q := fun P => passes P.val) e (fun a => by simp only [passes, hr])
  let flatten := Equiv.subtypeSubtypeEquivSubtypeInter
    (fun P : K[X] => P.natDegree ≤ k ∧ ∀ z, P.eval z ∈ S z) passes
  let regroup := Equiv.subtypeEquivRight (fun P : K[X] => show
      (P.natDegree ≤ k ∧ ∀ z, P.eval z ∈ S z) ∧ passes P ↔
        P.natDegree ≤ k ∧ ∀ z, marked z (P.eval z) from by
    constructor
    · rintro ⟨⟨hdeg, hS⟩, htest⟩
      exact ⟨hdeg, fun z => ⟨hS z, fun t ht => ht ▸ htest t⟩⟩
    · rintro ⟨hdeg, hmarked⟩
      exact ⟨⟨hdeg, fun z => (hmarked z).1⟩, fun t => (hmarked (x t)).2 t rfl⟩)
  let pack := (Equiv.subtypeSubtypeEquivSubtypeInter
    (fun P : K[X] => P.natDegree ≤ k) (fun P => ∀ z, marked z (P.eval z))).symm
  let encode := (colors.trans copies).trans (restrict.trans (flatten.trans (regroup.trans pack)))
  refine ⟨marked, addr, lists, encode, fun f i => ?_⟩
  let P := encode f
  change P.val.val.eval (addr i) ∈ Finset.univ.filter
    (fun y => marked (addr i) y ∧ hit i y = H.hit f.val (H.data i))
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, P.property _, ?_⟩
  change decide (read (dataRow i) ((e (copies (colors f)).val).val.eval (x (dataRow i))) ≠ 0) =
    H.hit f.val (H.data i)
  rw [hr]
  exact (hcopies (colors f) (.inl (H.data i))).trans (hcolors f (H.data i))

#print axioms vector_graph

end Andreev.Trace
