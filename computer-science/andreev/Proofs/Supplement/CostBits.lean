import CostLabels
import CostFlags
import FixedSingle

namespace Andreev.Cuts

open Andreev.Bit Andreev.Network Andreev.Projection DG285.Membership.FieldInput

variable {K : Type} {n : ℕ}

noncomputable def flagsOf {X : Type} (z : Numbering X) (p : X → Prop) : List Bool :=
  List.ofFn fun j => truthBit (p (z.elem j))

/-- The two constant indicators and the variable indicators for each polarity,
in the same field numbering as the table. -/
noncomputable def projectionBits (z : Numbering K)
    (u : K × K → Factor ℝ (Fin n × Bool)) :=
  let v := z.prod z
  let vars (b : Bool) := flagsOf (v.prod (Numbering.fin n))
    (fun e => u e.1 = Sum.inr (e.2,b))
  wordPair (flagsOf v (fun e => u e = Sum.inl 0))
    (wordPair (flagsOf v (fun e => u e = Sum.inl 1)) (wordPair (vars false) (vars true)))

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}

theorem flags_time {V : I → Type} {r : ∀ i, Numbering (V i)} {p : ∀ i, V i → Prop}
    (h : TestTime x r p) (q : ∀ i, V i → Prop) (e : ∀ i v, q i v ↔ p i v) :
    WordTime x (fun i => flagsOf (r i) (q i)) := by
  refine h.congr (fun _ => rfl) ?_
  intro i
  have eq : q i = p i := funext (fun v => propext (e i v))
  rw [eq]
  rfl

theorem projection_time {E : I → Type} [∀ i, Field (E i)] [∀ i, Fintype (E i)]
    {z : ∀ i, Numbering (E i)} {n m k : I → ℕ} (c : ∀ i, RawCircuit (n i) (m i))
    {w : ∀ i, ReadableTable (E i) (k i) (c i).accepted}
    (out : GridOutputTime x z w) (field : SizeTime x z)
    (num : SizeTime x (fun i => Numbering.fin (n i))) :
    ∃ u : ∀ i, E i × E i → Factor ℝ (Fin (n i) × Bool),
      (∀ i e, scalar (u i e) = 0 ∨ scalar (u i e) = 1) ∧
      (∀ i, imageNW (k i) (u i) = verifierSum (c i)) ∧
      WordTime x (fun i => projectionBits (z i) (u i)) := by
  choose u hu using (fun i => cost_labels (c i) (w i))
  obtain ⟨zero,one,var⟩ := out.flags field num
  have val (b : Bool) := flags_time (var b)
    (fun i e => u i e.1 = Sum.inr (e.2,b)) (fun i e => (hu i).2.2.2.2 e.1.1 e.1.2 e.2 b)
  exact ⟨u,fun i => (hu i).1,fun i => (hu i).2.1,
    (flags_time zero (fun i e => u i e = Sum.inl 0) (fun i e => (hu i).2.2.1 e.1 e.2)).pair
      ((flags_time one (fun i e => u i e = Sum.inl 1)
        (fun i e => (hu i).2.2.2.1 e.1 e.2)).pair ((val false).pair (val true)))⟩

#print axioms flags_time
#print axioms projection_time

end Andreev.Cuts
