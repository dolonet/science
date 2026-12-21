import TwoReadings

namespace Andreev.Two.Affine

variable {F X U : Type} [Field F]

def Separate (x : X ↪ F) (ξ : F) : Prop :=
  ∀ i j : ℕ, i < j → j ≤ 3 → ∀ u v, ξ ^ i * x u ≠ ξ ^ j * x v

theorem site_ne {x : X ↪ F} {ξ : F} (h : Separate x ξ) (i : X) : x i ≠ 0 := by
  intro hi
  exact h 0 1 (by decide) (by decide) i i (by simp [hi])

variable [Fintype X] [DecidableEq F]

def mu (x : X ↪ F) (ξ : F) (i : X) : F :=
  if ∃ v, 1 / x i = x v ∨ 1 / x i = ξ * x v then ξ ^ 2 else 1

def sites (x : X ↪ F) (a : U ↪ X) (ξ : F) : (X ⊕ (U ⊕ U)) → F
  | .inl i => x i
  | .inr (.inl u) => mu x ξ (a u) / x (a u)
  | .inr (.inr u) => ξ * x (a u)

variable {x : X ↪ F} {a : U ↪ X} {ξ : F}

theorem mu_ne (hξ : ξ ≠ 0) (i : X) : mu x ξ i ≠ 0 := by
  unfold mu
  split
  · exact pow_ne_zero _ hξ
  · exact one_ne_zero

private theorem low_ne_high (h : Separate x ξ) (i j : X) :
    (x i ≠ ξ ^ 2 * x j ∧ x i ≠ ξ ^ 3 * x j) ∧
    (ξ * x i ≠ ξ ^ 2 * x j ∧ ξ * x i ≠ ξ ^ 3 * x j) := by
  exact ⟨⟨by simpa using h 0 2 (by decide) (by decide) i j,
          by simpa using h 0 3 (by decide) (by decide) i j⟩,
         ⟨by simpa using h 1 2 (by decide) (by decide) i j,
          by simpa using h 1 3 (by decide) (by decide) i j⟩⟩

private theorem middle_separate (h : Separate x ξ) (i j : X) :
    (x j ≠ mu x ξ i / x i) ∧ (ξ * x j ≠ mu x ξ i / x i) := by
  unfold mu
  split
  · next hi =>
      have scaled : ξ ^ 2 / x i = ξ ^ 2 * (1 / x i) := by
        rw [← mul_div_assoc, mul_one]
      obtain ⟨k, hk | hk⟩ := hi
      · rw [scaled, hk]
        exact ⟨(low_ne_high h j k).1.1, (low_ne_high h j k).2.1⟩
      · rw [scaled, hk, ← mul_assoc, ← pow_succ]
        exact ⟨(low_ne_high h j k).1.2, (low_ne_high h j k).2.2⟩
  · next hi =>
      exact ⟨fun e => hi ⟨j, Or.inl e.symm⟩, fun e => hi ⟨j, Or.inr e.symm⟩⟩

private theorem middle_injective (hξ : ξ ≠ 0) (h : Separate x ξ) :
    Function.Injective (fun i : X => mu x ξ i / x i) := by
  intro i j e
  have cross := (div_eq_div_iff (site_ne h i) (site_ne h j)).mp e
  unfold mu at cross
  split at cross <;> split at cross
  · exact x.injective (mul_left_cancel₀ (pow_ne_zero _ hξ) cross).symm
  · exact False.elim ((low_ne_high h i j).1.1 (by simpa using cross.symm))
  · exact False.elim ((low_ne_high h j i).1.1 (by simpa using cross))
  · exact x.injective (by simpa using cross.symm)

theorem sites_injective (hξ : ξ ≠ 0) (h : Separate x ξ) :
    Function.Injective (sites x a ξ) := by
  have original_ne_scaled (i j : X) : x i ≠ ξ * x j := by
    simpa using h 0 1 (by decide) (by decide) i j
  intro p q e
  rcases p with i | (u | u) <;> rcases q with j | (v | v)
  · exact congrArg Sum.inl (x.injective e)
  · exact ((middle_separate h (a v) i).1 e).elim
  · exact (original_ne_scaled i (a v) e).elim
  · exact ((middle_separate h (a u) j).1 e.symm).elim
  · cases a.injective (middle_injective hξ h e)
    rfl
  · exact ((middle_separate h (a u) (a v)).2 e.symm).elim
  · exact (original_ne_scaled j (a u) e.symm).elim
  · exact ((middle_separate h (a v) (a u)).2 e).elim
  · cases a.injective (x.injective (mul_left_cancel₀ hξ e))
    rfl

end Andreev.Two.Affine

#print axioms Andreev.Two.Affine.site_ne
#print axioms Andreev.Two.Affine.mu_ne
#print axioms Andreev.Two.Affine.sites_injective
