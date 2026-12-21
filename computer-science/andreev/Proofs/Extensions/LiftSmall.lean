import OddRequest
import PrescribedTime

namespace Andreev.Bit

open DG285.Membership.FieldInput

theorem FieldRequest.small_cap {I : Type*} (i : I → FieldRequest)
    (room : ∀ j, (48504000000 : ℝ) * (i j).s * Real.logb 2 (Q (i j).f) ≤
      min ((i j).k : ℝ) (Real.sqrt (Q (i j).f)))
    (upper : ∀ j, (i j).k ≤ Q (i j).f / 3) :
    ∃ t : ∀ j, (i j).Table, SingleTime (fun j => (i j).word) (fun j => (i j).number) t := by
  let r (j : I) : BuildInput := {
    n := (i j).n, m := (i j).m, s := (i j).s, c := (i j).c, hs := (i j).hs, hm := (i j).hm
    p := (i j).p, f := (i j).f, monic := (i j).monic, k := (i j).k
    room := room j, upper := upper j }
  obtain ⟨w,h,_⟩ := prescribed_time
  let t (j : I) := w (r j)
  refine ⟨t, ⟨?_, h.addresses.reindex r, fun b => (h.lists b).reindex r⟩, ?_⟩
  · exact TestTime.ofBools (e := fun j => (i j).number.prod (i j).number)
      (a := fun j z => (t j).matrix z.1 z.2) (h.cells.reindex r)
  · exact h.forward.reindex (fun e : SingleAccept (fun j => (i j).c.accepted) => ⟨r e.1,e.2⟩)

#print axioms FieldRequest.small_cap

end Andreev.Bit
