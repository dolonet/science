import Grid.ComplexitySpace
import Grid.ComplexityClauseCopy

/-!
# Section 7 and Appendix A. The finite recognition theorem and the two reduction families

This entry point includes the online recognizer, the row-to-grid equivalences,
the reductions and the polynomial tests. Operation counts refer to the
traversal model. They do not measure the runtime of the proof checker.
-/

namespace Grid.Recognition.DFS
open Finset
variable {G : Type} [AddCommGroup G] [DecidableEq G]
variable {X A B T : Finset G} {f L H : Finset (Finset G)}

/-- Computing each mask bit by checking its shift and colour entails
exactly this many index triples before the final pass. -/
theorem mask_entries (hv : Valid X A B T) :
    (X ×ˢ (univ : Finset Bool) ×ˢ T).card ≤ 2*X.card^2 := by
  rw [card_product,card_product,card_univ,Fintype.card_bool]
  exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 (shifts_bound hv))).trans
    (by rw [pow_two]; exact (by ring : X.card * (2*X.card) = 2 * (X.card*X.card)).le)

/-- The theorem accounts for the capped rank scans and one complete final
pass, even on inputs that fail one of the preliminary checks. -/
theorem setup_and_scans (hf : ∀ F ∈ f, F ⊆ X) (A B T : Finset G) (d k c : ℕ) :
    d + c*X.card^k + c*visits X f A B T ≤ d + c*(k^k+10)*2^X.card := by
  have hc := visits_bound hf A B T
  have hh := Nat.add_le_add (absorb_polynomial X.card k) hc.le
  rw [← Nat.add_mul] at hh
  rw [Nat.add_assoc,← Nat.mul_add,Nat.mul_assoc c (k^k+10)]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hh) _

/-- Validity of a candidate is tested before it reaches the leaf comparisons.
The guard remains relevant on negative instances. -/
theorem checked_work (hf : ∀ F ∈ f, F ⊆ X) (hb : execBuffers X f = some (L,H))
    {o : Anchor G} {r : Restriction G} (hg : good o X r L H (A,B,T)) :
    let l := initialReads X f ++ finalReads X A B T
    l.Nodup ∧ l.length ≤ 2^X.card ∧
    visits X f A B T < 10 * 2^X.card ∧
    (visit X A B T none).peak ≤ X.card+1 ∧
    (X ×ˢ (univ : Finset Bool) ×ˢ T).card ≤ 2*X.card^2 := by
  obtain ⟨hl,hh⟩ := checked_reads hf hb hg
  exact ⟨hl,hh,visits_bound hf A B T,
    by simpa [visit] using peak_bound A B T none X.toList ∅ T,mask_entries hg.1⟩

theorem proposition15_scan {ι : Type} [Fintype ι] [DecidableEq ι] (n : ι → ℤ)
    (mode : Complexity.Mode) (g : Finset (Finset (ι → ℤ))) (hg : ∀ E ∈ g, E ⊆ screen n)
    (hx : (screen n).Nonempty) :
    let X := screen n
    let r := require n mode
    let result := runTest (axes ι) X g r
    (result.isSome = true ↔ g ∈ family n mode) ∧
    (∀ A B T, result = some (A,B,T) ↔
      Valid X A B T ∧ low (A ∪ B) = 0 ∧ r A B T ∧ g = table X A B T) ∧
    (initialReads X g).Nodup ∧ (initialReads X g).length ≤ 2^X.card ∧
    (∀ A B T, visits X g A B T < 10 * 2^X.card) ∧
    (∀ L H, execBuffers X g = some (L,H) →
      L.card ≤ X.card ∧ H.card ≤ X.card ∧
      ∀ A B T, good (axes ι) X r L H (A,B,T) →
        let l := initialReads X g ++ finalReads X A B T
        l.Nodup ∧ l.length ≤ 2^X.card ∧
        safe X A B T X.toList ∅ T ∧ (visit X A B T none).peak ≤ X.card+1) ∧
    Fintype.card (Slots X.card (univ.filter (fun i => 2 ≤ n i)).card) ≤
      11 * X.card + 10 := by
  dsimp only
  obtain ⟨h0,h1⟩ := initial_reads_bound hg
  refine ⟨grid_test _ _ _ hg,fun _ _ _ => runTest_spec _ hg _,h0,h1,visits_bound hg,
      ?_,slots_linear _ _ (omitted_axes hx)⟩
  intro L H hb
  obtain ⟨hl,hh,_⟩ := buffer_sizes hg hb
  refine ⟨hl,hh,?_⟩
  intro A B T hv
  obtain ⟨hn,hs⟩ := checked_reads hg hb hv
  obtain ⟨_,hsafe,hpeak,_⟩ := screen_registers hx hv.1 hv.2.1
  exact ⟨hn,hs,hsafe,hpeak⟩

end Grid.Recognition.DFS

