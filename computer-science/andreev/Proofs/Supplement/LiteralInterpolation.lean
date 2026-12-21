import LiteralBound
import Capacity

/-! Interpolation at cells selected on each graph separately.
The input need only be isolated among the accepted instances.
No fixed decoding addresses or bound on the number of witnesses is used. -/
namespace DG29.Literal
open DG29.Specialize Andreev.Projection
open scoped Classical BigOperators
noncomputable section

variable {I A K : Type} [Field K] {k H : ℕ} (S : K → K → Cell I)

abbrev BothSigns (i : I) := Σ b : Bool, Places S i b

/-- The selected row may depend on the accepted input, even for the same bit. -/
theorem sensitive_product [Fintype K] [Fintype A] [DecidableEq I]
    (z : A ↪ (I → Bool)) (j : Fin (k+1) ↪ I)
    (hp : ∀ a, ∃ f : BoundedPolynomial K k, Fits S (z a) f)
    (hi : ∀ a, Isolated S (z a) k) :
    Fintype.card A ≤ ∏ i, Fintype.card (BothSigns S (j i)) := by
  choose f hf using hp
  choose row hrow using fun a i => must_use S (hi a) (hf a) (j i)
  let pos (a : A) (i : Fin (k+1)) : BothSigns S (j i) :=
    ⟨z a (j i), (row a i, (f a).val.eval (row a i)), hrow a i⟩
  have inj : Function.Injective pos := by
    intro a b hab
    have rows : Function.Injective (row a) := by
      intro i l he
      have hh := hrow a i
      rw [he,hrow] at hh
      exact j.injective (Cell.literal.inj hh.symm).1
    have eq : f a = f b := by
      apply DG285.Capacity.evaluation_injective ⟨row a,rows⟩
      funext i
      have hv : (row a i, (f a).val.eval (row a i)) =
          (row b i, (f b).val.eval (row b i)) :=
        congrArg (fun p : BothSigns S (j i) => p.2.val) (congrFun hab i)
      change (f a).val.eval (row a i) = (f b).val.eval (row a i)
      exact (Prod.mk.inj hv).2.trans (congrArg (f b).val.eval (Prod.mk.inj hv).1.symm)
    exact z.injective (determined S (hi a) (hf a) (eq.symm ▸ hf b))
  simpa only [Fintype.card_pi] using Fintype.card_le_of_injective pos inj

theorem parity_product [Fintype K] [Fintype I] (yes : ComputesEven S k)
    (j : Fin (k+1) ↪ I) :
    2^(Fintype.card I - 1) ≤ ∏ i, Fintype.card (BothSigns S (j i)) := by
  let m := Fintype.card I - 1
  have hn := Fintype.card_le_of_embedding j
  rw [Fintype.card_fin] at hn
  let e : I ≃ Fin 0 ⊕ Fin (m+1) := Fintype.equivOfCardEq (by simp [m]; omega)
  obtain ⟨z,hz⟩ := even_cube 0 m
  let w : (Fin m → Bool) ↪ (I → Bool) :=
    ⟨fun a => z a ∘ e,fun a b he => z.injective (by
      funext i; obtain ⟨l,rfl⟩ := e.surjective i; exact congrFun he l)⟩
  have he (a) : evenWord (w a) := (reindex_even e _).mpr (hz a).1
  have iso (a) : Isolated S (w a) k :=
    fun i hf => even_flip (he a) i ((yes _).mp hf)
  simpa only [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,m] using
    sensitive_product S w j (fun a => (yes _).mpr (he a)) iso

/-- At most H occurrences of each signed variable, in arbitrary cells. -/
theorem parity_interpolation [Fintype K] [Fintype I] (hH : 1 ≤ H)
    (small : Width S H) (yes : ComputesEven S k) :
    2^(Fintype.card I - 1) ≤ (2*H)^(k+1) := by
  by_cases hk : k < Fintype.card I
  · obtain ⟨j⟩ : Nonempty (Fin (k+1) ↪ I) :=
      Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin]; omega)
    have h := (width_iff S).mp small
    calc
      _ ≤ _ := parity_product S yes j
      _ ≤ ∏ _i : Fin (k+1), 2*H := by
        apply Finset.prod_le_prod'
        intro i _
        have he := Fintype.card_sigma (α := Places S (j i))
        rw [Fintype.sum_bool] at he
        exact he.le.trans (by rw [two_mul]; exact Nat.add_le_add (h _ true) (h _ false))
      _ = _ := by simp
  · exact (Nat.pow_le_pow_right (by decide : 0 < 2)
      (by omega : Fintype.card I - 1 ≤ k+1)).trans
        (Nat.pow_le_pow_left (by omega : 2 ≤ 2*H) _)

theorem parity_interpolation_fin [Fintype K] {n : ℕ} (T : K → K → Cell (Fin n))
    (hH : 1 ≤ H) (small : Width T H) (yes : ComputesEven T k) :
    2^(n-1) ≤ (2*H)^(k+1) := by
  simpa only [Fintype.card_fin] using parity_interpolation T hH small yes

theorem once_by_interpolation [Fintype K] [Fintype I] (small : Width S 1)
    (yes : ComputesEven S k) : Fintype.card I - 2 ≤ k := by
  have h := parity_interpolation S le_rfl small yes
  rw [Nat.mul_one, Nat.pow_le_pow_iff_right (by decide : 1 < 2)] at h
  omega

#print axioms sensitive_product
#print axioms parity_product
#print axioms parity_interpolation
#print axioms parity_interpolation_fin
#print axioms once_by_interpolation
end
end DG29.Literal
