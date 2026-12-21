import PaperLinearFilters
import JumpRestrict

namespace Andreev.Bit.PaperLinear

open Polynomial Andreev.Trace.Jump

namespace Request

variable {r : Request} (w : r.Table)

/-- Independent filters intersect the list at each data address and leave
other lists fixed. The equivalence preserves the polynomial and its readings. -/
def Restricted (R : Fin r.val.m → (Fin r.val.u → ZMod r.val.p) → Prop) : Prop :=
    let lists := constrained w.marked r.val.address w.read R
    (∀ z, (∀ t, r.val.address t ≠ z) → lists z = w.marked z) ∧
    (∀ t, lists (r.val.address t) =
      {b | b ∈ w.marked (r.val.address t) ∧ R t (w.read t b)}) ∧
    ∃ e : {a : r.Label // ∀ t, R t (a.val t)} ≃ Fit r.val.k lists,
      (∀ a, (e a).val = (w.encode a.val).val) ∧
      (∀ P t, (e.symm P).val.val t = w.read t (P.val.eval (r.val.address t)))

theorem restrict (R : Fin r.val.m → (Fin r.val.u → ZMod r.val.p) → Prop) :
    Restricted w R := by
  unfold Restricted
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    ext b
    change (b ∈ w.marked z ∧ ∀ t, r.val.address t = z → R t (w.read t b)) ↔ b ∈ w.marked z
    exact ⟨And.left, fun hb => ⟨hb, fun t ht => (hz t ht).elim⟩⟩
  · intro t
    ext b
    change (b ∈ w.marked (r.val.address t) ∧
      ∀ s, r.val.address s = r.val.address t → R s (w.read s b)) ↔
      (b ∈ w.marked (r.val.address t) ∧ R t (w.read t b))
    refine ⟨fun h => ⟨h.1, h.2 t rfl⟩, fun h => ⟨h.1, ?_⟩⟩
    intro s hs
    rw [r.val.address_inj hs]
    exact h.2
  · obtain ⟨e, he⟩ := restrict_fit w.encode r.val.address w.read (fun a => a.val) w.reads R
    refine ⟨e, he, ?_⟩
    intro P t
    have eq := w.reads (e.symm P).val t
    rw [← he, Equiv.apply_symm_apply] at eq
    exact eq.symm

end Request

end Andreev.Bit.PaperLinear

namespace Andreev.Paper

open Andreev.Bit.PaperLinear

/-- Lemma 11 for the explicit field, address and action word. A single
construction works for every valid input and every subsequent choice of
independent row predicates. -/
theorem lemma11 :
    ∃ w : Construction, Runtime w ∧ FilterRuntime w ∧
      ∀ (r : Request) (R : Fin r.val.m → (Fin r.val.u → ZMod r.val.p) → Prop),
        Request.Restricted (w r) R := by
  obtain ⟨w, time⟩ := Request.construction
  exact ⟨w, runtime time, filter_runtime time, fun r R => Request.restrict (w r) R⟩

#print axioms Andreev.Bit.PaperLinear.Request.restrict
#print axioms Andreev.Paper.lemma11

end Andreev.Paper
