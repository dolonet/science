import PacketShare
import PacketUnique

namespace Andreev.Bit

open Andreev.Subfield

variable {I : Type*} {A : Type} {x : I → List A}
  {F K V : I → Type} [∀ i, Field (F i)] [∀ i, Field (K i)]
  [∀ i, Algebra (F i) (K i)] [∀ i, Fintype (F i)] [∀ i, Fintype (K i)]
  {f : ∀ i, Numbering (F i)} {k : ∀ i, Numbering (K i)}
  {r : I → ℕ} {q : ∀ i, Extension (F i) (K i) (r i)}
  [∀ i, Fintype (V i)] {v : ∀ i, Numbering (V i)} {a : ∀ i, Sites (q i) (V i)}
  {b : ∀ i, OrbitBasis (a i)} {g : ∀ i, Front (a i)}

variable [Fintype A] [∀ i, DecidableEq (K i)] (h : PacketClock x v f k b g)
  {d : ∀ i, V i → F i}

theorem PacketClock.inputEval (hd : MapTime x v f d) {z : ∀ i, K i}
    (hz : ValueTime x k z) (off : ∀ i, z i ∉ (g i).A) :
    ValueTime x k (fun i => ((g i).input (d i)).eval (z i)) := by
  have timed := h.field.ext.sum h.sites
    (fun i p => algebraMap (F i) (K i) (d i p) * (g i).weight (z i) p) ?_
  · refine timed.congr (fun _ => rfl) ?_
    intro i
    exact congrArg (fun w => marks ((k i).rank w).val)
      ((g i).data_eval ((g i).input_data (d i)) (off i)).symm
  · intro J B _ y s p env hp
    have localClock := h.pull s env
    have tower := localClock.field
    have value := (hd.pull s env).apply tower.base.size hp
    exact tower.ext.mul (tower.lift value) (localClock.weight (hz.pull s env) hp)

theorem PacketClock.inputStart (hd : MapTime x v f d) {j : ∀ i, V i × V i}
    (hj : ValueTime x (fun i => (v i).prod (v i)) j) :
    ValueTime x k (fun i => ((g i).input (d i)).eval ((b i).t (j i))) :=
  h.inputEval hd (h.starts.apply h.field.ext.size hj) (fun i => (b i).t_out (g i) (j i))

theorem PacketClock.inputNode (hd : MapTime x v f d) {p : ∀ i, (V i × V i) × Fin (r i)}
    (hp : ValueTime x (fun i => ((v i).prod (v i)).prod (Numbering.fin (r i))) p) :
    ValueTime x k (fun i => ((g i).input (d i)).eval ((b i).node (p i))) :=
  h.inputEval hd (h.nodes.apply h.field.ext.size hp)
    (fun i hi => (b i).disjoint (g i) hi ((b i).mem (p i)))

#print axioms Andreev.Bit.PacketClock.inputEval
#print axioms Andreev.Bit.PacketClock.inputStart
#print axioms Andreev.Bit.PacketClock.inputNode

end Andreev.Bit
