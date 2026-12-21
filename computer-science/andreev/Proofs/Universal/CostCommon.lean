import CostOrder
import CostField
import CostSingle
import CompactConstruction

namespace Andreev.Cost

open DG285.Plane DG285.Membership.FieldInput DG29.TraceControls
open Andreev.Bit Andreev.Network

def AllSingle (K : Type) [Field K] (k s : ℕ) : Prop :=
  ∀ {n g : ℕ} (c : RawCircuit n g), g ≤ s →
    ∃ R : ReadableTable K k c.accepted, ∀ i b, (R.symbols i b).card = 1

def SharedTrace (K : Type) [Field K] [Algebra Bit K] (k s B : ℕ) : Prop :=
  ∃ r : TraceSolution K s k, r.Small B ∧
    (s : ℝ) * Real.logb 2 s ≤ r.index.size ∧
    (r.index.size : ℝ) ≤ 20480 * s * Real.logb 2 s

private noncomputable def bits : Numbering Bit :=
  Numbering.ofEquiv (finTwoEquiv.trans scalarBit)

theorem at_input {C B : ℕ} (sep : SeparateTraceBound C) (common : CommonTraceBound C B)
    (a : TraceInput)
    (wide : (C : ℝ) * a.s ≤ min (a.k : ℝ) (Real.sqrt (Q a.f)))
    (gap : (C : ℝ) * a.s * Real.logb 2 a.s ≤ (Q a.f : ℝ) - a.k) :
    letI := residueFintype a.f a.monic
    letI : CharP (AdjoinRoot a.f) 2 := binary_char_of_order ((input_card a).trans a.card)
    letI : Algebra Bit (AdjoinRoot a.f) := ZMod.algebra _ _
    AllSingle (AdjoinRoot a.f) a.k a.s ∧ SharedTrace (AdjoinRoot a.f) a.k a.s B := by
  letI := residueFintype a.f a.monic
  letI : CharP (AdjoinRoot a.f) 2 := binary_char_of_order ((input_card a).trans a.card)
  letI : Algebra Bit (AdjoinRoot a.f) := ZMod.algebra _ _
  constructor
  · intro n g c hg
    let d : TraceSource a.s := ⟨n,g,c,hg⟩
    obtain ⟨T,_,_⟩ := sep bits (fun _ : Unit => a) (fun _ => d)
      (fun _ => wide) (fun _ => trace_input_gap a.hs gap)
    exact single_table (T ())
  · obtain ⟨r,_,_,ok⟩ := common bits (fun _ : Unit => a) (fun _ => wide) (fun _ => gap)
    exact ⟨r (),ok ()⟩

/-- For each large size, the choice of field comes before the circuit.
The same field works for the covering construction. -/
theorem common_order :
    ∃ D B : ℕ, 0 < D ∧ ∀ s : ℕ, D ≤ s →
      ∃ (K : Type) (_ : Field K) (_ : Fintype K) (_ : Algebra Bit K),
        (Fintype.card K : ℝ) ≤ D * (s : ℝ)^2 * Real.logb 2 s ∧
        AllSingle K (johnson (Fintype.card K)) s ∧
        SharedTrace K (johnson (Fintype.card K)) s B := by
  obtain ⟨C,B,pos,sep,common⟩ := Compact.trace_theorem.{0}.1
  refine ⟨scale C,B,by unfold scale; positivity,?_⟩
  intro s hs
  have h2 : 2 ≤ s := by
    have hc : 1 ≤ (C+1)^2 := Nat.succ_le_of_lt (by positivity)
    unfold scale at hs
    omega
  obtain ⟨m,hm,high,wide,gap⟩ := efficient_order C s hs
  obtain ⟨size,below⟩ := trace_input_limits h2 pos (trace_input_gap h2 gap)
  obtain ⟨a,ha,hq,hk⟩ := input_of_four hm h2 size below
  letI := residueFintype a.f a.monic
  letI : CharP (AdjoinRoot a.f) 2 := binary_char_of_order ((input_card a).trans a.card)
  letI : Algebra Bit (AdjoinRoot a.f) := ZMod.algebra _ _
  have ok := at_input sep common.weaken a (by rw [ha,hq,hk]; exact wide)
    (by rw [ha,hq,hk]; exact gap)
  refine ⟨AdjoinRoot a.f,inferInstance,inferInstance,inferInstance,?_⟩
  rw [input_card a,hq]
  rw [ha,hk] at ok
  exact ⟨high,ok⟩

#print axioms AllSingle
#print axioms SharedTrace
#print axioms at_input
#print axioms common_order

end Andreev.Cost
