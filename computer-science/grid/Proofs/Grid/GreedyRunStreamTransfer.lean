import Grid.GreedyRunStreamMeter
import Grid.GreedyRunPolynomial

/-! Putting the finite guard transducer, one clocked optimizer, and the
sequential DNF writer on the same polynomial ledger. -/
namespace Grid.GreedyRun
open ApproxRun Complexity BudgetRun
open Complexity.CookTableau (Scan)

def scanOrdinaryTruth (cap : ℕ) (C : Catalogue) (M : BitMachine) (c d : ℕ) (T : Truth) :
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
        let b := scanDnf T.arity raw
        (b.value,g.2+a.2+b.visits+1)

def scanOrdinaryTransfer (cap : ℕ) (C : Catalogue) (M : BitMachine) (c d : ℕ) : Runner := fun bits =>
  match readTruth bits with
  | none => (none,inputCharge bits.length)
  | some T =>
    let r := scanOrdinaryTruth cap C M c d T
    (r.1,inputCharge bits.length+r.2)

theorem scanOrdinary_value (cap : ℕ) (C : Catalogue) (M : BitMachine) (c d : ℕ)
    (bits : List Bool) :
    (scanOrdinaryTransfer cap C M c d bits).1 = (ordinaryTransfer cap C M c d bits).1 := by
  cases ht : readTruth bits with
  | none => simp [scanOrdinaryTransfer,ordinaryTransfer,ht]
  | some T =>
    by_cases hm : T.arity < cap
    · simp [scanOrdinaryTransfer,ordinaryTransfer,ht,scanOrdinaryTruth,runOrdinaryTruth,hm]
    · simp only [scanOrdinaryTransfer,ordinaryTransfer,ht,scanOrdinaryTruth,runOrdinaryTruth,
        if_neg hm,guardMachine_table]
      cases hs : (ordinary M c d (guardTable T).bits).1 <;>
        simp only [hs,scanDnf_exact,extractMeter_value]

private theorem scanDnfCap_mono {m m' L L' : ℕ} (hm : m ≤ m') (hL : L ≤ L') :
    scanDnfCap m L ≤ scanDnfCap m' L' := by
  unfold scanDnfCap scanStreamCap scanFrameCap frameSize termOutputBound
  gcongr

private theorem ordinary_length (M : BitMachine) (c d : ℕ) (bits out : List Bool)
    (h : (ordinary M c d bits).1 = some out) : out.length ≤ c*(bits.length+1)^d := by
  have hL := M.simulate_length (c*(bits.length+1)^d) (M.initial bits) out h
  simpa only [BitMachine.initial,List.length_nil,zero_add] using hL

theorem scanOrdinary_cost (cap : ℕ) (C : Catalogue) (M : BitMachine) (c d : ℕ) (bits : List Bool) :
    (scanOrdinaryTransfer cap C M c d bits).2 ≤
      (ordinaryTransfer cap C M c d bits).2 + scanDnfCap bits.length (suppliedBudget c d bits.length) := by
  cases ht : readTruth bits with
  | none =>
    simp only [scanOrdinaryTransfer,ordinaryTransfer,ht]
    exact Nat.le_add_right ..
  | some T =>
    by_cases hm : T.arity < cap
    · simp only [scanOrdinaryTransfer,ordinaryTransfer,ht,scanOrdinaryTruth,runOrdinaryTruth,if_pos hm]
      exact Nat.le_add_right ..
    · simp only [scanOrdinaryTransfer,ordinaryTransfer,ht,scanOrdinaryTruth,runOrdinaryTruth,
        if_neg hm,guardMachine_table]
      cases hs : (ordinary M c d (guardTable T).bits).1 with
      | none =>
        simp only [hs]
        exact Nat.le_add_right ..
      | some raw =>
        simp only [hs]
        have hbits := (readTruth_exact bits T).mp ht
        have ha : T.arity ≤ bits.length := by
          rw [← hbits,T.full]
          exact (Nat.lt_two_pow _).le
        have hl := ordinary_length M c d _ raw hs
        rw [guard_count,hbits] at hl
        have hc := (scanDnf_visits T.arity raw).trans (scanDnfCap_mono ha hl)
        dsimp only [suppliedBudget]
        omega

private theorem writer_bound (c d : ℕ) :
    HasBound (fun n _ => scanDnfCap n (suppliedBudget c d n)) := by
  have N := bound_first
  have R := bound_mul (bound_const c) (bound_pow d (bound_add (bound_mul (bound_const 4) N) (bound_const 1)))
  have W := bound_mul (bound_const 3) (bound_add N (bound_const 2))
  have F := bound_add (bound_add (bound_mul N (bound_add (bound_mul (bound_const 13) N)
    (bound_const 14))) N) (bound_const 13)
  have T := bound_add (bound_mul N (bound_add N (bound_const 3))) (bound_const 1)
  have S := bound_add (bound_add (bound_add (bound_add W (bound_const 1)) F) T) (bound_const 4)
  have h := bound_mul R (bound_add S (bound_const 1))
  exact bound_add (bound_add (bound_add h
    (bound_mul N (bound_add (bound_mul (bound_const 10) N) (bound_const 4))))
    (bound_mul (bound_const 11) N)) (bound_const 18)

theorem scanOrdinary_polynomial (cap : ℕ) (C : Catalogue) (M : BitMachine) (c d : ℕ) :
    ∃ K e : ℕ, ∀ bits, (scanOrdinaryTransfer cap C M c d bits).2 ≤ K*(bits.length+1)^e := by
  obtain ⟨K,e,h⟩ := (ordinaryTransfer_polynomial cap C M c d).1
  have hh : HasBound (fun n _ => K*(n+1)^e) :=
    bound_mul (bound_const K) (bound_pow e (bound_add bound_first (bound_const 1)))
  obtain ⟨K',e',h'⟩ := bound_add hh (writer_bound c d)
  exact ⟨K',e',fun bits => (scanOrdinary_cost cap C M c d bits).trans
    ((Nat.add_le_add_right (h bits) _).trans (by simpa only [Nat.add_zero] using h' bits.length 0))⟩

/-- The wrapper calls the ordinary clocked optimizer once on large
truth tables and uses the finite catalogue on the remaining sizes.
The consumed output is a genuine list of DNF bits. -/
theorem scanOrdinary_approx {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1)
    (full : Bool) (M : BitMachine) (c d : ℕ) (h : TemplateApprox full ε (ordinary M c d)) :
    let cap := Row.approximationThreshold ε
    let C := computedCatalogue cap
    DnfApprox (ε/2) (scanOrdinaryTransfer cap C M c d) := by
  dsimp only
  intro T
  obtain ⟨out,r,ho,hp,hr⟩ := ordinaryTransfer_approx hε hε' full M c d h T
  exact ⟨out,r,by rwa [scanOrdinary_value],hp,hr⟩

theorem ordinaryOptimizer_transfer {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1)
    (full : Bool) (M : BitMachine) (c d : ℕ) (h : TemplateApprox full ε (ordinary M c d)) :
    let cap := Row.approximationThreshold ε
    let C := computedCatalogue cap
    DnfApprox (ε/2) (scanOrdinaryTransfer cap C M c d) ∧
      ∃ K e : ℕ, ∀ bits, (scanOrdinaryTransfer cap C M c d bits).2 ≤ K*(bits.length+1)^e :=
  ⟨scanOrdinary_approx hε hε' full M c d h,scanOrdinary_polynomial _ _ M c d⟩

/-- To use the standard single-machine Khot–Saket premise, the actual
wrapper still needs a single-machine simulation. This lemma records
exactly the observable correctness that the simulation must prove. -/
theorem scanKhotSaket_of_lowering (NPInDeterministicQuasipolynomial : Prop)
    (khotSaket : ∀ δ : ℝ, 0 < δ → δ < 1 →
      (∃ (M : BitMachine) (c d : ℕ), DnfApprox δ (ordinary M c d)) →
        NPInDeterministicQuasipolynomial)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) (full : Bool)
    (M : BitMachine) (c d : ℕ) (h : TemplateApprox full ε (ordinary M c d))
    (lowering : ClockedOutput (scanOrdinaryTransfer (Row.approximationThreshold ε)
      (computedCatalogue (Row.approximationThreshold ε)) M c d)) :
    NPInDeterministicQuasipolynomial := by
  apply ordinaryKhotSaket_of_lowering _ khotSaket hε hε' full M c d h
  obtain ⟨M',c',d',H⟩ := lowering
  exact ⟨M',c',d',fun T => (H T).trans (scanOrdinary_value _ _ M c d T.bits)⟩

end Grid.GreedyRun
