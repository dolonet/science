import NetPlanTime
import NetSize

namespace Andreev.Bit

open Andreev.Network Andreev.Unroll

theorem ToProgram.inputs (i : ToProgram) : i.n ≤ i.size.val := by
  have inj : Function.Injective i.c.input := by
    intro a b eq
    have h := i.c.input_node a
    rw [eq, i.c.input_node b] at h
    cases h
    rfl
  exact Nat.le_trans (by simpa using Fintype.card_le_of_injective i.c.input inj) i.fits

/-- A common family is chosen before the size, input circuit and setting.
The linear-size restriction applies even to settings unused by the compiler. -/
structure UniversalFamily where
  factor : ℕ
  linear : ℕ
  gates : CircuitSize → ℕ
  circuit : ∀ s, RawCircuit (programCount s + s.val) (gates s)
  size : ∀ s, gates s ≤ factor * (s.val * (Nat.log 2 s.val + 1))
  count : ∀ s, programCount s ≤ 209 * (s.val * (Nat.log 2 s.val + 1))
  lower : ∀ s, s.val ≤ gates s
  build : WordTime sizeWord (fun s => circuitWord (circuit s))
  program : WordTime ToProgram.word (fun i => List.ofFn i.bits)
  realizes : ∀ i : ToProgram, ∀ x : Fin i.size.val → Bool,
    (circuit i.size).accepted (Fin.append i.bits x) ↔
      i.c.accepted (fun a => x (Fin.castLE i.inputs a)) ∧ ∀ a : Fin i.size.val, i.n ≤ a.val → x a = false
  fixed : ∀ s, ∀ σ : Fin (programCount s) → Bool, ∃ m ≤ linear * s.val,
    ∃ c : RawCircuit s.val m, ∀ x,
      c.accepted x ↔ (circuit s).accepted (Fin.append σ x)

theorem universal_circuit : Nonempty UniversalFamily := by
  have sz : WordTime sizeWord (fun s => marks s.val) := WordTime.self _
  have lay := sz.layout (fun s => s.property)
  have net := lay.net (fun s => network_big s.val)
  obtain ⟨g,_,make⟩ := plan_circuits_size (Fin 6) 0
  obtain ⟨c,time,ok⟩ := make net
  obtain ⟨B,fix⟩ := fixed_setting_linear
  refine ⟨211+98*g,B,fun s => universalCost g s.val,c,
    fun s => universalCost_upper s.property g,fun s => program_bound s.property,
    fun s => universalCost_lower s.val g,time,ToProgram.time,?_,?_⟩
  · intro i x
    exact (ok i.size _).trans ((netPlan_correct _ _ x).trans
      (compileBits_correct i.c i.fits i.inputs _ x))
  · intro s σ
    have small : 2^networkDepth s.val ≤ 6*s.val :=
      (network_small s.property).trans (Nat.mul_le_mul_right _ (by decide))
    obtain ⟨m,hm,C,hC⟩ := fix s.property (network_big s.val) small (decodeProgram σ)
    exact ⟨m,hm,C,fun x => (hC x).trans
      ((ok s (Fin.append σ x)).trans (netPlan_correct _ _ x)).symm⟩

#print axioms ToProgram.inputs
#print axioms UniversalFamily
#print axioms universal_circuit

end Andreev.Bit
