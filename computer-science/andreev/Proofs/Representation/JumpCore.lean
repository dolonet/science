import JumpExtra

namespace Andreev.Trace.Jump

open Polynomial Andreev.Bit

variable {K T Y : Type} [Field K] [Fintype K] {p : ℕ} [Fact p.Prime] [CharP K p]
  [Algebra (ZMod p) K] [AddCommGroup Y] [Module (ZMod p) Y]

abbrev Fit (k : ℕ) (S : K → Set K) :=
  {P : K[X] // P.natDegree ≤ k ∧ ∀ z, P.eval z ∈ S z}

/-- Input to the two-cap argument before imposing any restrictions on the readings. -/
structure Core (p h D : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
    [Module (ZMod p) Y] (x : T → K) (U : Submodule (ZMod p) (T → Y)) where
  M : K[X]
  C : K[X]
  monic : C.Monic
  small : M.natDegree < C.natDegree
  degree : D+1 = (p-1)*C.natDegree
  agree : ∀ t, C.eval (x t) = M.eval (x t)
  nz : ∀ t, M.eval (x t) ≠ 0
  η : K →ₗ[ZMod p] Y
  ℓ : K →ₗ[ZMod p] Y
  shift : ∀ a, η (a^p - a) = ℓ a
  const : ∀ y, (fun _ : T => y) ∈ U
  encode : ↥U ≃ {P : K[X] // P.natDegree ≤ D ∧ Pass p h C (M * P)}
  read : ∀ v t, η ((encode v).val.eval (x t) / M.eval (x t)^(p-1)) = v.val t

variable {h D : ℕ} {x : T → K} {U : Submodule (ZMod p) (T → Y)}
  (d : Core p h D x U)

def Core.offset (a : K) : ↥U := ⟨fun _ => d.ℓ a,d.const _⟩

theorem Core.offset_zero : d.offset 0 = 0 := by
  ext
  simp [Core.offset]

theorem Core.offset_prime (a : K) (b : ZMod p) :
    d.offset (a + algebraMap (ZMod p) K b) = d.offset a := by
  have hb : (algebraMap (ZMod p) K b)^p = algebraMap (ZMod p) K b := by
    rw [← map_pow,ZMod.pow_card]
  apply Subtype.ext
  funext _
  change d.ℓ _ = d.ℓ _
  rw [map_add,← d.shift (algebraMap (ZMod p) K b),hb,sub_self,map_zero,add_zero]

#print axioms Andreev.Trace.Jump.Core.offset_zero
#print axioms Andreev.Trace.Jump.Core.offset_prime

end Andreev.Trace.Jump
