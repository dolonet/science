import Grid.TruthWords

/-! The three truth-table decisions with a common word-address space,
including inputs rejected during or after the initial scans. -/
namespace Grid.Recognition.RandomAccess
open Finset DFS Setup
open Complexity (Mode)

theorem proposition15 {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℤ}
    (hx : (screen n).Nonempty) (m : Mode) (e : Order (screen n))
    (input : Address (screen n).card → Bool) :
    let X := screen n
    let f := positives e input
    let result := charged n m f
    let reads := (schedule n m f).map (address e)
    (result.1.isSome = true ↔ f ∈ family n m) ∧
    (∀ A B T, result.1 = some (A,B,T) ↔
      Valid X A B T ∧ low (A ∪ B) = 0 ∧ require n m A B T ∧ f = table X A B T) ∧
    reads.Nodup ∧ reads.length ≤ 2^X.card ∧
    (∀ E ∈ schedule n m f, E ∈ f ↔ input (address e E) = true) ∧
    (∀ x, unpack e x ∈ f ↔ input x = true) ∧
    result.2 ≤ Fintype.card ι + (50*2*6^6 + 10) * 2^X.card ∧
    Fintype.card (Slots X.card (univ.filter (fun i => 2 ≤ n i)).card) ≤
      11 * X.card + 10 := by
  have hf := inside e input
  obtain ⟨hok,he,hc⟩ := proposition15_metered hx hf m
  obtain ⟨hd,hl,hs⟩ := admissible hf m
  refine ⟨hok,he,hd.map_on (fun E h F k => address_inj e (hs E h) (hs F k)),?_,
    fun E h => query e input (hs E h),exact_table e input,hc,?_⟩
  · simpa only [List.length_map] using hl
  · exact (proposition15_scan n m _ hf hx).2.2.2.2.2.2

end Grid.Recognition.RandomAccess
