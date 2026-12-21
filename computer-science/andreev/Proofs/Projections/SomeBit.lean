import ModularNode

namespace Andreev.Modular

open scoped BigOperators Classical

variable {p n : ℕ} [Fact p.Prime] {I : Type} [DecidableEq I] [Fintype I]

theorem fits_some (t : ℕ) (target result : Bool) (b : Fin n → Finset I → Bool) :
    Fits t (Op.someBit (p := p) target result) b := by
  let S := Finset.univ.filter (fun x : Finset I => ∃ i, b i x = target)
  let w (x : Finset I) (i : Fin n) := polar target (flag p (b i x))
  have hw (x : Finset I) (hx : x ∈ S) : ∃ i, w x i ≠ 0 := by
    obtain ⟨i, hi⟩ := (Finset.mem_filter.mp hx).2
    exact ⟨i, by
      simp only [w, polar_flag]
      simp [hi, flag]⟩
  letI : DecidableEq (ZMod p) := Classical.decEq _
  obtain ⟨c, hc⟩ := linear_repeat S w hw t
  let E := S.filter (fun x => ∀ r, ∑ i, c r i * w x i = 0)
  let F (v : Fin n → ZMod p) :=
    polar result (1 - ∏ r, (1 - (∑ i, c r i * polar target (v i)) ^ (p - 1)))
  refine ⟨E, F, ?_, ?_, ?_⟩
  · rw [ZMod.card] at hc
    exact hc.trans (by simpa [S, Fintype.card_finset] using
      Finset.card_filter_le (Finset.univ : Finset (Finset I)) (fun x => ∃ i, b i x = target))
  · intro x hx
    by_cases h : ∃ i, b i x = target
    · have hS : x ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
      have hn : ¬ ∀ r, ∑ i, c r i * w x i = 0 :=
        fun hall => hx (Finset.mem_filter.mpr ⟨hS, hall⟩)
      obtain ⟨r, hr⟩ := not_forall.mp hn
      have hz : (∏ r, (1 - (∑ i, c r i * w x i) ^ (p - 1))) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ r)
          (by rw [ZMod.pow_card_sub_one_eq_one hr, sub_self])
      change polar result (1 - ∏ r, (1 - (∑ i, c r i * w x i) ^ (p - 1))) = _
      simp only [hz, sub_zero, Op.eval, if_pos h]
      cases result <;> simp [polar, flag]
    · have hw0 (i : Fin n) : w x i = 0 := by
        have hi : b i x ≠ target := fun he => h ⟨i, he⟩
        simp only [w, polar_flag]
        simp [hi, flag]
      have hp : p - 1 ≠ 0 := Nat.sub_ne_zero_of_lt (Fact.out : p.Prime).one_lt
      change polar result (1 - ∏ r, (1 - (∑ i, c r i * w x i) ^ (p - 1))) = _
      simp only [hw0, mul_zero, Finset.sum_const_zero, zero_pow hp, sub_zero,
        Finset.prod_const_one, sub_self, Op.eval, if_neg h]
      cases result <;> simp [polar, flag]
  · intro d v hv
    have hsum (r : Fin t) :
        Deg I (ZMod p) d (fun x => ∑ i, c r i * polar target (v i x)) :=
      Deg.sum Finset.univ _ (fun i _ => (polar_degree target (hv i)).scale (c r i))
    have hprod :=
      Deg.prod Finset.univ (fun r x => 1 - (∑ i, c r i * polar target (v i x)) ^ (p - 1))
        (fun r _ => (Deg.fixed 1).sub ((hsum r).pow (p - 1)))
    simpa only [F, factor, Finset.card_univ, Fintype.card_fin, Nat.mul_assoc] using
      polar_degree result ((Deg.fixed 1).sub hprod)

#print axioms Andreev.Modular.fits_some

end Andreev.Modular
