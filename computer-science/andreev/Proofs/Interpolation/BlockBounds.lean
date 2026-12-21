import GatePlan

namespace Andreev.Unroll

open Andreev.Bit Andreev.Network DG285.Grid

universe u

/-- One fixed block width works for the entire uniformly described family. -/
theorem program_circuits_size (A : Type) [Fintype A] :
    ∃ g : ℕ, 0 < g ∧
      ∀ {I : Type u} {X : Type} [Fintype X] {x : I → List X}
        {n r : I → ℕ} {p : ∀ i, Program A (n i) (r i)},
        ProgramTime x p → (∀ i, 0 < r i) →
        ∃ c : ∀ i, RawCircuit (n i) (total (n i) g (r i)),
          WordTime x (fun i => circuitWord (c i)) ∧
          ∀ i b, ∃ z, (p i).Agrees b z ∧ (c i).eval b (c i).output = z (r i - 1) := by
  obtain ⟨g, lib, hg, correct⟩ := truthBlocks A
  refine ⟨g, hg, ?_⟩
  intro I X _ x n r p h hr
  exact ⟨fun i => compile lib hg (p i), compile_time lib hg h,
    fun i b => compile_eval lib hg correct (p i) (hr i) b⟩

/-- The same block construction gives an exact size for a single program. -/
theorem program_circuit_size (A : Type) [Fintype A] :
    ∃ g : ℕ, 0 < g ∧
      ∀ {n r : ℕ} (p : Program A n r), 0 < r →
        ∃ c : RawCircuit n (total n g r),
          ∀ b, ∃ z, p.Agrees b z ∧ c.eval b c.output = z (r - 1) := by
  obtain ⟨g, lib, hg, correct⟩ := truthBlocks A
  refine ⟨g, hg, ?_⟩
  intro n r p hr
  exact ⟨compile lib hg p, compile_eval lib hg correct p hr⟩

#print axioms program_circuits_size
#print axioms program_circuit_size

end Andreev.Unroll
