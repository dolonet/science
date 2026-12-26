import Grid.GreedyRunGuardMachine

/-! The unbounded optimizer in this transfer is one ordinary clocked
machine. The input rewrite is a finite bit transducer and the output
rewrite is the charged signed-DNF printer. This file spells out the
remaining machine-lowering requirement separately. -/
namespace Grid.GreedyRun
open ApproxRun Complexity

def ordinary (M : BitMachine) (c d : ℕ) : Runner := (Program.clocked M c d).execute

def runOrdinaryTruth (cap : ℕ) (C : Catalogue) (M : BitMachine) (c d : ℕ) (T : Truth) :
    Option (List Bool) × ℕ :=
  if T.arity < cap then lookup T.bits C
  else
    let g := guardMachine.run 5 1 T.bits
    match g.1 with
    | none => (none,g.2)
    | some bits =>
      let a := ordinary M c d bits
      match a.1 with
      | none => (none,g.2+a.2+1)
      | some raw =>
        let b := extractMeter T.arity raw
        (b.1,g.2+a.2+b.2+1)

def ordinaryTransfer (cap : ℕ) (C : Catalogue) (M : BitMachine) (c d : ℕ) : Runner := fun bits =>
  match readTruth bits with
  | none => (none,inputCharge bits.length)
  | some T =>
    let r := runOrdinaryTruth cap C M c d T
    (r.1,inputCharge bits.length+r.2)

theorem ordinaryTruth_value (cap : ℕ) (C : Catalogue) (M : BitMachine) (c d : ℕ) (T : Truth) :
    (runOrdinaryTruth cap C M c d T).1 = (runTruth cap C (ordinary M c d) T).1 := by
  by_cases hm : T.arity < cap
  · simp [runOrdinaryTruth,runTruth,hm]
  · simp only [runOrdinaryTruth,runTruth,if_neg hm,guardMachine_table,guardTable]
    cases h : (ordinary M c d (guardMeter T).1.bits).1 <;> simp only [h]

theorem ordinaryTransfer_value (cap : ℕ) (C : Catalogue) (M : BitMachine) (c d : ℕ)
    (bits : List Bool) :
    (ordinaryTransfer cap C M c d bits).1 = (transfer cap C (ordinary M c d) bits).1 := by
  cases ht : readTruth bits <;> simp only [ordinaryTransfer,transfer,ht,ordinaryTruth_value]

theorem ordinaryTruth_cost (cap : ℕ) (C : Catalogue) (M : BitMachine) (c d : ℕ) (T : Truth) :
    (runOrdinaryTruth cap C M c d T).2 ≤ (runTruth cap C (ordinary M c d) T).2 +
      (guardMachine.run 5 1 T.bits).2 := by
  by_cases hm : T.arity < cap
  · simp only [runOrdinaryTruth,runTruth,if_pos hm]
    exact Nat.le_add_right ..
  · simp only [runOrdinaryTruth,runTruth,if_neg hm,guardMachine_table,guardTable]
    cases h : (ordinary M c d (guardMeter T).1.bits).1 <;>
      simp only [h] <;> omega

theorem ordinaryTransfer_cost (cap : ℕ) (C : Catalogue) (M : BitMachine) (c d : ℕ)
    (bits : List Bool) :
    (ordinaryTransfer cap C M c d bits).2 ≤ (transfer cap C (ordinary M c d) bits).2 +
      (guardMachine.run 5 1 bits).2 := by
  cases ht : readTruth bits with
  | none =>
    simp only [ordinaryTransfer,transfer,ht]
    exact Nat.le_add_right ..
  | some T =>
    simp only [ordinaryTransfer,transfer,ht]
    have hb := (readTruth_exact bits T).mp ht
    have hh := ordinaryTruth_cost cap C M c d T
    rw [hb] at hh
    exact (Nat.add_le_add_left hh _).trans_eq (Nat.add_assoc ..).symm

private theorem extract_paid (m : ℕ) (a out : List Bool)
    (h : (extractMeter m a).1 = some out) : out.length ≤ (extractMeter m a).2 := by
  by_cases hm : a.length % frameSize (m+2) = 0
  · simp only [extractMeter,if_pos hm] at h ⊢
    have he := Option.some.inj h
    rw [← he,List.length_append]
    omega
  · simp [extractMeter,hm] at h

theorem ordinaryTransfer_polynomial (cap : ℕ) (C : Catalogue) (M : BitMachine) (c d : ℕ) :
    Polynomial (ordinaryTransfer cap C M c d) := by
  have h := transfer_polynomial (M.polynomial c d) cap C
  obtain ⟨K,e,he⟩ := h.1
  let E := max e 1
  refine ⟨⟨K+6,E,fun bits => ?_⟩,?_⟩
  · have hh : 1 ≤ bits.length+1 := Nat.succ_le_succ (Nat.zero_le _)
    have hp := Nat.pow_le_pow_right hh (le_max_left e 1)
    have hq := Nat.pow_le_pow_right hh (le_max_right e 1)
    have hg : (guardMachine.run 5 1 bits).2 ≤ 6*(bits.length+1)^1 := by
      simp only [BitMachine.run,pow_one]
      omega
    rw [Nat.add_mul]
    apply (ordinaryTransfer_cost cap C M c d bits).trans
    exact Nat.add_le_add ((he bits).trans (Nat.mul_le_mul_left K hp))
      (hg.trans (Nat.mul_le_mul_left 6 hq))
  · intro bits out ho
    cases ht : readTruth bits with
    | none => simp [ordinaryTransfer,ht] at ho
    | some T =>
      by_cases hm : T.arity < cap
      · have ho' := ho
        rw [ordinaryTransfer_value] at ho'
        have hp := h.2 bits out ho'
        simpa only [ordinaryTransfer,transfer,ht,runOrdinaryTruth,runTruth,if_pos hm] using hp
      · simp only [ordinaryTransfer,ht,runOrdinaryTruth,if_neg hm,guardMachine_table] at ho ⊢
        cases hs : (ordinary M c d (guardTable T).bits).1 with
        | none => simp [hs] at ho
        | some a =>
          simp only [hs] at ho ⊢
          have he := extract_paid T.arity a out ho
          omega

theorem ordinaryTransfer_approx {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1)
    (full : Bool) (M : BitMachine) (c d : ℕ) (h : TemplateApprox full ε (ordinary M c d)) :
    let cap := Row.approximationThreshold ε
    let C := computedCatalogue cap
    DnfApprox (ε/2) (ordinaryTransfer cap C M c d) := by
  dsimp only
  intro T
  obtain ⟨out,r,ho,hp,hr⟩ := transfer_approx hε hε' le_rfl _ (computedCatalogue_exact _)
    full (ordinary M c d) h T
  exact ⟨out,r,by rwa [ordinaryTransfer_value],hp,hr⟩

/-- The outstanding lowering statement need only preserve the output
on correctly sized truth tables. A physical implementation may have
any behaviour on malformed inputs. -/
def ClockedOutput (run : Runner) : Prop :=
  ∃ (M : BitMachine) (c d : ℕ), ∀ T : Truth, (ordinary M c d T.bits).1 = (run T.bits).1

theorem ordinaryKhotSaket_of_lowering (NPInDeterministicQuasipolynomial : Prop)
    (khotSaket : ∀ δ : ℝ, 0 < δ → δ < 1 →
      (∃ (M : BitMachine) (c d : ℕ), DnfApprox δ (ordinary M c d)) →
        NPInDeterministicQuasipolynomial)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) (full : Bool)
    (M : BitMachine) (c d : ℕ) (h : TemplateApprox full ε (ordinary M c d))
    (lowering : ClockedOutput (ordinaryTransfer (Row.approximationThreshold ε)
      (computedCatalogue (Row.approximationThreshold ε)) M c d)) :
    NPInDeterministicQuasipolynomial := by
  obtain ⟨M',c',d',H⟩ := lowering
  refine khotSaket (ε/2) (by linarith) (by linarith) ⟨M',c',d',fun T => ?_⟩
  obtain ⟨out,r,ho,hp,hr⟩ := ordinaryTransfer_approx hε hε' full M c d h T
  exact ⟨out,r,by rwa [H T],hp,hr⟩

end Grid.GreedyRun
