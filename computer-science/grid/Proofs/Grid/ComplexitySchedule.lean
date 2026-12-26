import Grid.ComplexityRecognizer

/-! # Appendix A. Rank schedule of the capped recognizer

The list of attempts records a whole rank when entered. If the buffer
overflows partway through it, charging the rest of that rank gives an
upper bound on the actual probes and traversal work.
-/
namespace Grid.Recognition.DFS
open Finset
variable {G : Type} [AddCommGroup G] [DecidableEq G]
variable {X E : Finset G} {f L : Finset (Finset G)}

noncomputable def attempts (X : Finset G) (f : Finset (Finset G)) (rev : Bool) :
    ℕ → ℕ → List ℕ
  | _, 0 => []
  | k, r+1 => rank X.card rev k ::
    (if readRank X f rev k = some ∅ then attempts X f rev (k+1) r else [])

theorem rank_twice {k n : ℕ} (h : k ≤ n) (rev : Bool) :
    rank n rev (rank n rev k) = k := by
  cases rev <;> simp [rank,h]
  omega

theorem attempts_spec (X : Finset G) (f : Finset (Finset G)) (rev : Bool)
    (k r : ℕ) (h : k+r ≤ X.card+1) :
    let l := attempts X f rev k r
    l.Nodup ∧ ∀ j ∈ l, j ≤ X.card ∧ k ≤ rank X.card rev j ∧ rank X.card rev j < k+r := by
  induction r generalizing k with
  | zero => simp [attempts]
  | succ r ih =>
    have hk : k ≤ X.card := by omega
    have hh : rank X.card rev k ≤ X.card := by cases rev <;> simp [rank,hk]
    have eq := rank_twice hk rev
    obtain ⟨hl,hs⟩ := ih (k+1) (by omega)
    rw [attempts]
    split
    · refine ⟨List.nodup_cons.mpr ⟨?_,hl⟩,?_⟩
      · intro hm
        have := (hs _ hm).2.1
        omega
      · intro j hj
        rcases List.mem_cons.mp hj with rfl|hj
        · exact ⟨hh,eq.ge,by omega⟩
        · have := hs _ hj
          omega
    · simp [eq,hh]

theorem attempts_stop (hf : ∀ F ∈ f, F ⊆ X) (rev : Bool) (k r : ℕ)
    (h : k+r ≤ X.card+1) (he : E ∈ f) (hw : k ≤ wt X rev E) :
    ∀ j ∈ attempts X f rev k r, rank X.card rev j ≤ wt X rev E := by
  induction r generalizing k with
  | zero => simp [attempts]
  | succ r ih =>
    intro j hj
    have hk : k ≤ X.card := by omega
    rw [attempts] at hj
    rcases List.mem_cons.mp hj with rfl|hj
    · rwa [rank_twice hk]
    split at hj
    · rename_i h0
      have hn : wt X rev E ≠ k := by
        intro heq
        have hm : E ∈ (Scan.rankSet X (wt X rev) k).filter (· ∈ f) :=
          mem_filter.mpr ⟨Scan.mem_rank.mpr ⟨hf _ he,heq⟩,he⟩
        have hne := (nonempty_iff_ne_empty.mp ⟨E,hm⟩)
        rw [readRank_eq _ _ _ hk] at h0
        simp [cap,hne] at h0
      exact ih _ (by omega) (by omega) _ hj
    · contradiction

noncomputable def firstRanks (X : Finset G) (f : Finset (Finset G)) :=
  attempts X f false 0 (X.card+1)

noncomputable def nextRanks (X : Finset G) (f : Finset (Finset G)) :=
  match pass X f false 0 (X.card+1) with
  | none => []
  | some L => if L = ∅ then [] else attempts X f true 0 (X.card-(sample L).card)

noncomputable def used (X : Finset G) (f : Finset (Finset G)) :=
  firstRanks X f ++ nextRanks X f

theorem next_spec (X : Finset G) (f : Finset (Finset G)) :
    let r := X.card-(sample (Scan.up X f).1).card
    nextRanks X f = [] ∨ nextRanks X f = attempts X f true 0 r := by
  rw [nextRanks,first_eq,cap]
  by_cases h : (Scan.up X f).1.card ≤ X.card
  · rw [if_pos h]
    dsimp only
    split
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rw [if_neg h]
    exact Or.inl rfl

theorem first_stop (hf : ∀ F ∈ f, F ⊆ X) (he : E ∈ f) :
    ∀ j ∈ firstRanks X f, j ≤ E.card :=
  attempts_stop hf false 0 _ (by omega) he (Nat.zero_le _)

theorem used_spec (hf : ∀ F ∈ f, F ⊆ X) :
    (used X f).Nodup ∧ (used X f).toFinset ⊆ range (X.card+1) := by
  obtain ⟨h1,b1⟩ := attempts_spec X f false 0 (X.card+1) (by omega)
  rw [used]
  rcases next_spec X f with h|h
  · rw [h,List.append_nil]
    exact ⟨h1,fun j hj => mem_range.mpr (Nat.lt_succ.mpr (b1 _ (List.mem_toFinset.mp hj)).1)⟩
  let p := (sample (Scan.up X f).1).card
  by_cases hn : f.Nonempty
  · have hm := Scan.min_sample hf hn
    obtain ⟨h2,b2⟩ := attempts_spec X f true 0 (X.card-p) (by omega)
    rw [h]
    refine ⟨List.nodup_append.mpr ⟨h1,h2,List.disjoint_left.mpr ?_⟩,?_⟩
    · intro j hj hk
      have hp : j ≤ p := first_stop hf hm.1 _ hj
      have hq : X.card-j < 0+(X.card-p) := (b2 _ hk).2.2
      omega
    · intro j hj
      rcases List.mem_append.mp (List.mem_toFinset.mp hj) with hj|hj
      · exact mem_range.mpr (Nat.lt_succ.mpr (b1 _ hj).1)
      · exact mem_range.mpr (Nat.lt_succ.mpr (b2 _ hj).1)
  · have empty : nextRanks X f = [] := by
      rw [nextRanks,first_eq,Scan.up_eq hf]
      simp [not_nonempty_iff_eq_empty.mp hn,lowerList,cap]
    rw [empty,List.append_nil]
    exact ⟨h1,fun j hj => mem_range.mpr (Nat.lt_succ.mpr (b1 _ (List.mem_toFinset.mp hj)).1)⟩

/-- All rank traversals run with empty masks. Only the verification traversal
uses the recovered template. Its work is included even on early rejection. -/
noncomputable def visits (X : Finset G) (f : Finset (Finset G)) (A B T : Finset G) :=
  ((used X f).map (fun k => (visit X ∅ ∅ ∅ (some k)).calls)).sum +
  (visit X A B T none).calls

theorem visits_bound (hf : ∀ F ∈ f, F ⊆ X) (A B T : Finset G) :
    visits X f A B T < 10 * 2^X.card := by
  obtain ⟨hn,hk⟩ := used_spec hf
  have hc := total_visits ∅ ∅ ∅ X hk
  unfold visits
  rw [← List.sum_toFinset _ hn]
  unfold visit at hc ⊢
  rw [full_calls] at hc ⊢
  exact hc

end Grid.Recognition.DFS

