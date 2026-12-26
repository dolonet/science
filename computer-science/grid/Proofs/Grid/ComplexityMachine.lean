import Grid.ComplexityExecute

/-!
# Appendix A. Direct execution of both passes and the final comparison

The recursive algorithm visits rank prefixes and passes buffers between
children without constructing either a tree or a list of probes. Lists of
probes in the cost theorems are observations used to count its work.
-/
namespace Grid.Recognition.DFS
open Finset
variable {G : Type} [AddCommGroup G] [DecidableEq G]
variable {X A B T : Finset G} {f L H : Finset (Finset G)}

noncomputable def execPass (X : Finset G) (f : Finset (Finset G)) (rev : Bool) :
    ℕ → ℕ → Option (Finset (Finset G))
  | _, 0 => some ∅
  | k, r+1 =>
    let h := rankExec X f (rank X.card rev k)
    if h = some ∅ then execPass X f rev (k+1) r else h

theorem execPass_eq (X : Finset G) (f : Finset (Finset G)) (rev : Bool) (k r : ℕ) :
    execPass X f rev k r = pass X f rev k r := by
  induction r generalizing k with
  | zero => rfl
  | succ r ih => simp only [execPass,pass,rankExec_eq,ih]

noncomputable def execBuffers (X : Finset G) (f : Finset (Finset G)) :
    Option (Finset (Finset G) × Finset (Finset G)) := do
  let L ← execPass X f false 0 (X.card+1)
  if L = ∅ then return (∅,∅)
  let R ← execPass X f true 0 (X.card-(sample L).card)
  return (L,(if R = ∅ then L else R).image (fun F => X \ F))

theorem execBuffers_eq (X : Finset G) (f : Finset (Finset G)) :
    execBuffers X f = buffers X f := by
  simp only [execBuffers,execPass_eq,buffers]

noncomputable def runTest (o : Anchor G) (X : Finset G) (f : Finset (Finset G))
    (r : Restriction G) : Option (Description G) := by
  classical
  exact match execBuffers X f with
    | none => none
    | some (L,H) =>
      let c := recover o L H
      if good o X r L H c then
        if execute c.1 c.2.1 c.2.2 none (inspect c.1.card (X.card-c.2.1.card) f)
            X.toList ∅ c.2.2 () = some () then some c else none
      else none

theorem runTest_eq (o : Anchor G) (X : Finset G) (f : Finset (Finset G))
    (r : Restriction G) : runTest o X f r = recognize o X f r := by
  classical
  rw [runTest,recognize,execBuffers_eq]
  cases buffers X f with
  | none => rfl
  | some p =>
    obtain ⟨L,H⟩ := p
    dsimp only
    simp only [compare_exec]

theorem record_prefix (n : ℕ) (f : Finset (Finset G)) (xs : List (Finset G × Finset G))
    {b c : Buffer G} (h : Capacity n b) (e : feed (record n f) xs b = some c) :
    Capacity n c :=
  feed_preserves (Capacity n) _ (fun E S _ _ => record_capacity _ _ E S) xs h e

theorem buffer_sizes (hf : ∀ F ∈ f, F ⊆ X) (hb : execBuffers X f = some (L,H)) :
    L.card ≤ X.card ∧ H.card ≤ X.card ∧
    L = lowerList f ∧ H = upperList X f := by
  rw [execBuffers_eq,buffers_eq hf,Scan.summary_eq hf] at hb
  dsimp only at hb
  split at hb
  · rename_i h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hb)
    exact ⟨h.1,h.2,rfl,rfl⟩
  · contradiction

theorem checked_reads (hf : ∀ F ∈ f, F ⊆ X) (hb : execBuffers X f = some (L,H))
    {o : Anchor G} {r : Restriction G} (hg : good o X r L H (A,B,T)) :
    let l := initialReads X f ++ finalReads X A B T
    l.Nodup ∧ l.length ≤ 2^X.card := by
  obtain ⟨_,_,hl,hh⟩ := buffer_sizes hf hb
  apply read_once hf hg.1
  rw [Scan.summary_eq hf,← hl,← hh,hg.2.2.2.1,hg.2.2.2.2]

theorem initial_reads_bound (hf : ∀ F ∈ f, F ⊆ X) :
    (initialReads X f).Nodup ∧ (initialReads X f).length ≤ 2^X.card := by
  obtain ⟨h1,h2⟩ := initial_spec hf
  refine ⟨h1,?_⟩
  rw [← List.toFinset_card_of_nodup h1,← card_powerset]
  exact card_le_card fun _ h => mem_powerset.mpr (h2 _ (List.mem_toFinset.mp h))

theorem runTest_spec (o : Anchor G) (hf : ∀ F ∈ f, F ⊆ X) (r : Restriction G) :
    runTest o X f r = some (A,B,T) ↔
      Valid X A B T ∧ o.loc (A ∪ B) = 0 ∧ r A B T ∧ f = table X A B T := by
  rw [runTest_eq,recognize_exact o hf]

theorem grid_test {ι : Type} [Fintype ι] [DecidableEq ι] (n : ι → ℤ)
    (mode : Complexity.Mode) (g : Finset (Finset (ι → ℤ))) (hg : ∀ E ∈ g, E ⊆ screen n) :
    (runTest (axes ι) (screen n) g (require n mode)).isSome = true ↔ g ∈ family n mode := by
  rw [runTest_eq,recognize_success _ hg,normalized_family]

end Grid.Recognition.DFS

