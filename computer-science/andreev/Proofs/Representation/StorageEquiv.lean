import ResidueDigits

namespace Andreev.Trace

open Polynomial

variable {K I : Type} [Field K] [Fintype K] [Fintype I] [Nonempty I]
  {p h : ℕ} [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
  {Q B : I → K[X]} {M C : K[X]} {m D : ℕ}

private theorem degree_total (st : Storage Q B M C m) (hm : 0 < m)
    (hD : D + 1 = (p-1)*C.natDegree) :
    M.natDegree < C.natDegree ∧ M.natDegree + D < p*C.natDegree := by
  have hp := (Fact.out : p.Prime).pos
  have hs : (p-1)*C.natDegree + C.natDegree = p*C.natDegree := by
    rw [← Nat.succ_mul, show (p-1).succ = p by omega]
  have := st.cdeg
  have := st.mdeg
  omega

/-- All solutions, including the zero polynomial, are determined by the digits. -/
theorem Storage.code_equiv (st : Storage Q B M C m) (hm : 0 < m)
    (hq : Fintype.card K = p^h) (hh : 2 ≤ h)
    (hc : C.natDegree ≤ p^((h-1)/2)) (hD : D + 1 = (p-1)*C.natDegree) :
    ∃ e : (I → ZMod p) ≃ {Z : K[X] // Z.natDegree ≤ D ∧ Pass p h C (M*Z)},
      ∀ a, M * (e a).val = delta p C (store B a) := by
  obtain ⟨hl,htot⟩ := degree_total st hm hD
  have hpos : 0 < C.natDegree := (Nat.zero_le _).trans_lt hl
  have exists_code (a : I → ZMod p) :
      ∃ Z : K[X], Z.natDegree ≤ D ∧ Pass p h C (M*Z) ∧ M*Z = delta p C (store B a) := by
    obtain ⟨Z,hZ⟩ := st.store_delta a
    refine ⟨Z,?_,hZ ▸ pass_delta hq C (store B a),hZ.symm⟩
    by_cases hz : Z = 0
    · simp [hz]
    have hn : store B a ≠ 0 := by
      intro hz'
      have hp := (Fact.out : p.Prime).ne_zero
      exact mul_ne_zero st.mne hz (by rw [← hZ,hz']; simp [delta,hp])
    have hd := delta_degree (p := p) C _ hn ((st.store_low a).trans hl)
    rw [hZ,natDegree_mul st.mne hz] at hd
    have := st.store_low a
    omega
  choose f deg test hf using exists_code
  let code (a : I → ZMod p) : {Z : K[X] // Z.natDegree ≤ D ∧ Pass p h C (M*Z)} :=
    ⟨f a,deg a,test a⟩
  have inj : Function.Injective code := by
    intro a b hab
    have he : f a = f b := congrArg Subtype.val hab
    apply st.store_inj (p := p)
    apply delta_injective (p := p) hpos ((st.store_low a).trans hl) ((st.store_low b).trans hl)
    rw [← hf, ← hf, he]
  have surj : Function.Surjective code := by
    rintro ⟨Z,hZ,testZ⟩
    have hdeg := (natDegree_mul_le (p := M) (q := Z)).trans
      (Nat.add_le_add_left hZ M.natDegree)
    obtain ⟨G,⟨hg,eq⟩,_⟩ := (complete_test hq hh C _ hpos hc (hdeg.trans_lt htot)).mp testZ
    have low : G.natDegree < M.natDegree := by
      by_cases hz : G = 0
      · rw [hz,natDegree_zero,st.mdeg]
        exact Nat.mul_pos (by decide) Fintype.card_pos
      have hh' := delta_degree (p := p) C _ hz hg
      rw [← eq] at hh'
      omega
    obtain ⟨a,rfl⟩ := st.recover (p := p) low ⟨Z,eq.symm⟩
    exact ⟨a, Subtype.ext (mul_left_cancel₀ st.mne ((hf a).trans eq.symm))⟩
  exact ⟨Equiv.ofBijective code ⟨inj,surj⟩,hf⟩

#print axioms Storage.code_equiv

end Andreev.Trace
