import GeometryTime
import OffNodes

namespace Andreev.Bit

open scoped BigOperators

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {K : I → Type} [∀ i, Field (K i)] [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]
  {k : ∀ i, Numbering (K i)} {S : ∀ i, Finset (K i)} {z : ∀ i, K i}

theorem FieldTime.nodalValue (h : FieldTime x k) (hs : TestTime x k (fun i a => a ∈ S i))
    (hz : ValueTime x k z) : ValueTime x k (fun i => Andreev.Two.nodalValue (S i) (z i)) := by
  refine (h.prod h.size (fun i a => if a ∈ S i then z i - a else 1) ?_).congr
    (fun _ => rfl) ?_
  · intro J B _ y s a env ha
    have ops := h.pull s env
    simpa only [truthBit_iff] using
      ValueTime.cond ((hs.pull s env).apply ha) (ops.sub (hz.pull s env) ha) ops.one
  · intro i
    have filter_eq : Finset.univ.filter (fun a => a ∈ S i) = S i := by
      ext a
      simp
    apply congrArg (fun value => marks ((k i).rank value).val)
    change (∏ a : K i, if a ∈ S i then z i - a else 1) = ∏ a ∈ S i, (z i - a)
    rw [← Finset.prod_filter, filter_eq]

theorem FieldTime.nodalSlope (h : FieldTime x k) (hs : TestTime x k (fun i a => a ∈ S i))
    (hz : ValueTime x k z) : ValueTime x k (fun i => Andreev.Two.nodalSlope (S i) (z i)) := by
  apply h.nodalValue _ hz
  refine TestTime.build (fun i a => a ∈ (S i).erase (z i)) h.size ?_
  intro J B _ y s a env ha
  simpa only [Finset.mem_erase] using
    ((ha.eq (hz.pull s env)).truthNot.truthAnd ((hs.pull s env).apply ha))

#print axioms Andreev.Bit.FieldTime.nodalValue
#print axioms Andreev.Bit.FieldTime.nodalSlope

end Andreev.Bit
