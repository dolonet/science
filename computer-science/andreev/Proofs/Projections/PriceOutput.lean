import PriceProgram
import NormalizeProgram
import WitnessWindow

namespace Andreev.VNP

open DG29.NW MvPolynomial
open scoped Classical

variable {V A R : Type} [Field R] {n D : ℕ}

/-- The output degree suffices, even if intermediate gates have larger degree. -/
theorem Positive.output {x : Fin n → MvPolynomial (V ⊕ A) R}
    (px : Positive (V ⊕ A) R x) (i : Fin n) (c : R)
    (hd : (C c + x i).totalDegree ≤ D) {Y I : Type} {u : Y → I → Bool}
    {w : Y → A → Bool} (hw : ∀ a, Checks u 1 (fun y => w y a = true)) :
    HasSum u (price n D + refreshCost n D (lookupCost D) + 100)
      (fun y => plug (w y) (C c + x i)) := by
  let v := joinRead u (mark (A := Bool))
  let top : PowerSlot D := ⟨D,Nat.lt_succ_self _⟩
  have large : 7 ≤ lookupCost D := by
    have hh : 0 < (D+1)*(D+1)*(D+1) := by positivity
    unfold lookupCost
    omega
  have start (k : Fin n) : Reads v (lookupCost D) (fun z => initialDemand i z.2 k) := by
    have he := (mark_read (u := u) (A := Bool)).map (fun b => initialDemand i b k)
    rw [Fintype.card_bool] at he
    exact he.mono large
  have h : Priced x D (price n D) := px.priced D
  have ht : Reads v (lookupCost D) (fun _ => top) := (Reads.const top).mono (by omega)
  have he := h.update px (w := w ∘ Prod.fst) (e := fun z => initialDemand i z.2)
    (fun a => (hw a).pull Prod.fst Sum.inl (fun _ _ => rfl)) ht start
  have sc := (mark_read (u := u) (A := Bool)).scalar (V := V) (fun b => if b then 1 else c)
  refine ((sc.mul he).choice.mono ?_).congr (fun y => ?_)
  · rw [Fintype.card_bool]
    omega
  · have eq := congrArg (plug (w y)) (demand_seed x i c hd)
    rw [map_sum] at eq
    refine Eq.trans ?_ eq
    apply Finset.sum_congr (by ext; simp)
    intro b _
    simp [quoteDemand,top,plug]

theorem certificate_sum {f : MvPolynomial V R} (h : CircuitCertificate D f) :
    HasSum closedRead
      (price (3*D) D + refreshCost (3*D) D (lookupCost D) + D + 200) (fun _ => f) := by
  obtain ⟨A, ha, p, hb, ⟨k,x,i,hk,hx,he⟩, hd, rfl⟩ := h
  obtain ⟨n,y,hn,hy,hw⟩ := hx.normalize
  obtain ⟨j,c,hj⟩ := hw i
  rw [← he,hj] at hd ⊢
  let v := joinRead closedRead (id : (A → Bool) → A → Bool)
  have bits (a : A) : Checks v 1 (fun z => z.2 a = true) :=
    (Checks.bit (Sum.inr a)).mono (by decide)
  have valid : Checks id 1 (Set.range (id : (A → Bool) → A → Bool)) :=
    (Checks.const True).congr (fun x => ⟨fun _ => ⟨x, rfl⟩, fun _ => trivial⟩)
  have out := hy.output j c hd (w := Prod.snd) bits
  have hsize : n ≤ 3*D := by omega
  have hp := price_mono (D := D) hsize
  have hr : refreshCost n D (lookupCost D) ≤ refreshCost (3*D) D (lookupCost D) := by
    unfold refreshCost stampCost
    gcongr
  exact (HasSum.capture Function.injective_id valid out).mono (by omega)

#print axioms Positive.output
#print axioms certificate_sum

end Andreev.VNP
