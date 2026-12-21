import JumpScalar
import TraceControls

namespace Andreev.Six

open FiniteDimensional
open DG29.TraceControls

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- Translating by a representative identifies a linear fiber with the kernel. -/
private def fiberEquivKer {V : Type*} [AddCommGroup V] [Module Bit V]
    (f : V →ₗ[Bit] Bit) (b : Bit) (z : V) (hz : f z = b) :
    {x : V // f x = b} ≃ ↥(LinearMap.ker f) where
  toFun x := ⟨x.val - z, LinearMap.mem_ker.mpr (by rw [map_sub, x.property, hz, sub_self])⟩
  invFun x := ⟨x.val + z, by rw [map_add, LinearMap.mem_ker.mp x.property, hz, zero_add]⟩
  left_inv x := Subtype.ext (sub_add_cancel x.val z)
  right_inv x := Subtype.ext (by
    change (x.val + z) - z = x.val
    simp)

/-- Each fiber of a surjective binary functional on sixteen vectors has three bit coordinates. -/
theorem linearFiber_bits {V : Type*} [AddCommGroup V] [Module Bit V] [Fintype V]
    (hV : Fintype.card V = 16) (f : V →ₗ[Bit] Bit) (hf : Function.Surjective f) (b : Bit) :
    Nonempty ({x : V // f x = b} ≃ (Fin 3 → Bit)) := by
  letI : Module.Finite Bit V := by
    classical
    exact ⟨⟨Finset.univ, by rw [Finset.coe_univ, Submodule.span_univ]⟩⟩
  have hn : finrank Bit V = 4 := by
    apply Nat.pow_right_injective (by decide : 2 ≤ 2)
    simpa only [ZMod.card, hV] using (card_eq_pow_finrank (K := Bit) (V := V)).symm
  have hk := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hf, finrank_top, finrank_self, hn] at hk
  let B := finBasisOfFinrankEq Bit ↥(LinearMap.ker f) (n := 3) (by omega)
  obtain ⟨z, hz⟩ := hf b
  exact ⟨(fiberEquivKer f b z hz).trans B.equivFun.toEquiv⟩

private theorem card_of_bits {A : Type*} (h : Nonempty (A ≃ (Fin 3 → Bit))) :
    Nat.card A = 8 := by
  obtain ⟨e⟩ := h
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  decide

section Trace

variable {K : Type} [Field K] [Fintype K] [CharP K 2] [Algebra Bit K]

private theorem bitTrace_spec {d : ℕ} (hK : Fintype.card K = 2 ^ d) (x : K) (b : Bit) :
    bitTrace hK x = b ↔ Andreev.Trace.tr 2 d x = algebraMap Bit K b := by
  have hzero := bitTrace_eq_zero hK x
  change bitTrace hK x = 0 ↔ Andreev.Trace.tr 2 d x = 0 at hzero
  have htr := DG29.TraceKernel.traceValue_bit hK x
  change Andreev.Trace.tr 2 d x = 0 ∨ Andreev.Trace.tr 2 d x = 1 at htr
  have hb : ∀ a : Bit, a = 0 ∨ a = 1 := by decide
  rcases hb b with rfl | rfl
  · simpa only [map_zero] using hzero
  · have hone : ∀ a : Bit, a = 1 ↔ a ≠ 0 := by decide
    rw [map_one, hone]
    exact hzero.not.trans (by rcases htr with h | h <;> simp [h])

private theorem bitTrace_surjective {d : ℕ} (hK : Fintype.card K = 2 ^ d) (hd : 0 < d) :
    Function.Surjective (bitTrace hK) := by
  intro b
  obtain ⟨x, hx⟩ := (Andreev.Trace.Jump.trace_onto (p := 2) hK hd).2 b
  exact ⟨x, (bitTrace_spec hK x b).mpr hx⟩

/-- Each layer of the absolute trace over a field of order sixteen encodes three bits. -/
theorem traceFiber_bits (hK : Fintype.card K = 16) (b : Bit) :
    Nonempty ({x : K // Andreev.Trace.tr 2 4 x = algebraMap Bit K b} ≃ (Fin 3 → Bit)) := by
  have hpow : Fintype.card K = 2 ^ 4 := hK.trans (by decide)
  obtain ⟨e⟩ := linearFiber_bits hK (bitTrace hpow) (bitTrace_surjective hpow (by decide)) b
  exact ⟨(Equiv.subtypeEquivRight fun x => (bitTrace_spec hpow x b).symm).trans e⟩

theorem traceFiber_card (hK : Fintype.card K = 16) (b : Bit) :
    Nat.card {x : K // Andreev.Trace.tr 2 4 x = algebraMap Bit K b} = 8 :=
  card_of_bits (traceFiber_bits hK b)

/-- An external symbol check over a field of order sixteen also encodes three bits per layer. -/
theorem symbolCheckFiber_bits (hK : Fintype.card K = 2 ^ (2 * 2))
    (T : Finset K) {v : K} (hv : v ∉ T) (b : Bit) :
    Nonempty ({x : K // symbolCheck hK T v x = b} ≃ (Fin 3 → Bit)) := by
  apply linearFiber_bits hK
  intro a
  obtain ⟨x, hx⟩ := bitTrace_surjective hK (by decide) a
  let s := (DG29.TraceKernel.locator T).eval v ^ 2
  have hsi : s⁻¹ ≠ 0 := symbolCheck_scale_ne_zero T hv
  have hs : s ≠ 0 := fun h => hsi (by rw [h, inv_zero])
  refine ⟨s * x, ?_⟩
  change bitTrace hK (s⁻¹ * (s * x)) = a
  rwa [inv_mul_cancel_left₀ hs]

theorem symbolCheckFiber_card (hK : Fintype.card K = 2 ^ (2 * 2))
    (T : Finset K) {v : K} (hv : v ∉ T) (b : Bit) :
    Nat.card {x : K // symbolCheck hK T v x = b} = 8 :=
  card_of_bits (symbolCheckFiber_bits hK T hv b)

end Trace

#print axioms Andreev.Six.linearFiber_bits
#print axioms Andreev.Six.traceFiber_bits
#print axioms Andreev.Six.traceFiber_card
#print axioms Andreev.Six.symbolCheckFiber_bits
#print axioms Andreev.Six.symbolCheckFiber_card

end Andreev.Six
