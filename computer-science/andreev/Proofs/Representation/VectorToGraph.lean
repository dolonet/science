import LinearReadout
import VectorCopy
import PinColors

namespace Andreev.Bit

open Andreev.Comparison Andreev.Network Andreev.Trace Polynomial

/-- Refine the vector table by the row tests and retain the original graph readout. -/
theorem VectorTable.graph {V E D K F T L J : Type} [Field K] [Field F]
    [DecidableEq V] [DecidableEq F] {H : Graph V E D} {l : T → L} {r : T → J}
    {y : T → K} {k : ℕ} (a : VectorTable y (labels F (Fin 2 → F) l r) k)
    (enc : ZMod 3 ↪ (Fin 2 → F))
    (M : CopyMap (pinGraph H) (tail l J) (head L r)) (inj : Function.Injective y) :
    ∃ (g : GraphTable H K k) (δ : {f // H.Passes f} → ↥(labels F (Fin 2 → F) l r)),
      (∀ i, g.address i = y (M.place ((pinGraph H).data i))) ∧
      (∀ z u, u ∈ g.marked z ↔
        u ∈ a.marked z ∧ ∀ t, y t = z → rowTest M (pinTest H enc) t (a.read t u)) ∧
      (∀ i u, g.read i u = decide (a.read (M.place ((pinGraph H).data i)) u ≠ 0)) ∧
      (∀ f, (g.encode f).val = (a.encode (δ f)).val) ∧
      ∀ f t, (δ f).val t =
        enc (f.val (M.owner (head L r t))) - enc (f.val (M.owner (tail l J t))) := by
  obtain ⟨colors, hcolor, hcolorHit⟩ := exact_pin_colors H enc
  obtain ⟨copies, hcopy, hcopyHit⟩ := exact_vector_copy F M (pinTest H enc)
  let test := rowTest M (pinTest H enc)
  let marked (z : K) : Set K := {u | u ∈ a.marked z ∧ ∀ t, y t = z → test t (a.read t u)}
  let dataRow : D ↪ T := (pinGraph H).data.trans M.place
  let address : D ↪ K := dataRow.trans ⟨y, inj⟩
  let read (i : D) (u : K) : Bool := decide (a.read (dataRow i) u ≠ 0)
  let passes (P : K[X]) : Prop := ∀ t, test t (a.read t (P.eval (y t)))
  let restrict := Equiv.subtypeEquiv
    (p := fun b => ∀ t, test t (b.val t)) (q := fun P => passes P.val)
    a.encode (fun b => by simp only [passes, a.reads])
  let flatten := Equiv.subtypeSubtypeEquivSubtypeInter
    (fun P : K[X] => P.natDegree ≤ k ∧ ∀ z, P.eval z ∈ a.marked z) passes
  let regroup := Equiv.subtypeEquivRight (fun P : K[X] => show
      (P.natDegree ≤ k ∧ ∀ z, P.eval z ∈ a.marked z) ∧ passes P ↔
        P.natDegree ≤ k ∧ ∀ z, P.eval z ∈ marked z from by
    constructor
    · rintro ⟨⟨hdeg, hmarked⟩, htest⟩
      exact ⟨hdeg, fun z => ⟨hmarked z, fun t ht => ht ▸ htest t⟩⟩
    · rintro ⟨hdeg, hmarked⟩
      exact ⟨⟨hdeg, fun z => (hmarked z).1⟩, fun t => (hmarked (y t)).2 t rfl⟩)
  let encode := (colors.trans copies).trans (restrict.trans (flatten.trans regroup))
  let δ (f : {f // H.Passes f}) := (copies (colors f)).val
  have reads (f : {f // H.Passes f}) (i : D) :
      read i ((encode f).val.eval (address i)) = H.hit f.val (H.data i) := by
    change decide (a.read (dataRow i) ((a.encode (δ f)).val.eval (y (dataRow i))) ≠ 0) = _
    rw [a.reads]
    exact (hcopyHit (colors f) (.inl (H.data i))).trans (hcolorHit f (H.data i))
  refine ⟨⟨address, marked, read, encode, reads⟩, δ, fun _ => rfl, fun _ _ => Iff.rfl,
    fun _ _ => rfl, fun _ => rfl, fun f t => ?_⟩
  change (copies (colors f)).val.val t = _
  rw [hcopy, hcolor, hcolor, sub_sub_sub_cancel_right]

#print axioms VectorTable.graph

end Andreev.Bit
