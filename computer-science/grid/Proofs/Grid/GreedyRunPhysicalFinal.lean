import Grid.GreedyRunPhysicalExact
import Grid.GreedyRunPhysicalClock

/-! The transfer is itself a single ordinary clocked machine. The
external approximation implication is only used after that machine
has been constructed and its output identified. -/
namespace Grid.GreedyRun.Physical
open ApproxRun Complexity Control BudgetRun
open Capture (tracks)
open Stacks (Trace)

theorem lowered_exact (cap : ℕ) (C : Catalogue) (M : BitMachine) (c d : ℕ) (full : Bool) (ε : ℝ)
    (HC : ExactOn cap C) (H : TemplateApprox full ε (ordinary M c d)) :
    ∃ K e, ∀ T : Truth, (ordinary (lowered cap C M) K e T.bits).1 =
      (ordinaryTransfer cap C M c d T.bits).1 := by
  obtain ⟨K,e,hK⟩ := physical_bound cap C c d
  refine ⟨K,e,fun T => ?_⟩
  obtain ⟨out,hs,hout⟩ := stages_exact cap C M c d full ε HC H T
  rw [hout]
  exact @Stacks.toBit_simulate (Label cap C M) Mark tracks (labelCode cap C M) inferInstance
    (machine cap C M) T.bits out _ hs _ (hK T.bits.length)

end Grid.GreedyRun.Physical

namespace Grid.GreedyRun
open ApproxRun Complexity

/-- An ordinary optimizer for either row-template task yields an
ordinary optimizer for DNF. The new machine's single input tape is
the original truth table and its output is the signed-DNF stream. -/
theorem ordinaryOptimizer_clocked {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1)
    (full : Bool) (M : BitMachine) (c d : ℕ) (H : TemplateApprox full ε (ordinary M c d)) :
    ∃ (M' : BitMachine) (c' d' : ℕ), DnfApprox (ε/2) (ordinary M' c' d') := by
  let cap := Row.approximationThreshold ε
  let C := computedCatalogue cap
  obtain ⟨c',d',H'⟩ := Physical.lowered_exact cap C M c d full ε (computedCatalogue_exact _) H
  refine ⟨Physical.lowered cap C M,c',d',fun T => ?_⟩
  obtain ⟨out,r,hO,hP,hR⟩ := ordinaryTransfer_approx hε hε' full M c d H T
  exact ⟨out,r,by rwa [H' T],hP,hR⟩

/-- Only the external Khot–Saket implication enters the lower bound.
The source and target optimizers use the same ordinary machine type. -/
theorem ordinaryKhotSaket_clocked (NPInDeterministicQuasipolynomial : Prop)
    (khotSaket : ∀ δ : ℝ, 0 < δ → δ < 1 →
      (∃ (M : BitMachine) (c d : ℕ), DnfApprox δ (ordinary M c d)) →
        NPInDeterministicQuasipolynomial)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) (full : Bool)
    (M : BitMachine) (c d : ℕ) (H : TemplateApprox full ε (ordinary M c d)) :
    NPInDeterministicQuasipolynomial :=
  khotSaket (ε/2) (by linarith) (by linarith) (ordinaryOptimizer_clocked hε hε' full M c d H)

end Grid.GreedyRun
