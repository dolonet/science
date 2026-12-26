import Grid.ComplexitySchedule

/-! # Appendix A. No repeated probe on the physical traversal order -/

namespace Grid.Recognition.DFS
open Finset
variable {G : Type} [AddCommGroup G] [DecidableEq G]
variable {X E A B T : Finset G} {f L : Finset (Finset G)}

/-- This follows the cap guard of the collector, including the overflow probe. -/
def observed (n : ℕ) (f : Finset (Finset G)) :
    List (Finset G) → Finset (Finset G) → List (Finset G)
  | [], _ => []
  | E::es, s => E :: (if E ∈ f then
      if (insert E s).card ≤ n then observed n f es (insert E s) else []
    else observed n f es s)

theorem observed_sub (n : ℕ) (f : Finset (Finset G)) (l : List (Finset G)) (s : Finset (Finset G)) :
    (observed n f l s).Sublist l := by
  induction l generalizing s with
  | nil => exact List.Sublist.refl _
  | cons E es ih =>
    rw [observed]
    apply List.Sublist.cons₂
    split
    · split
      · exact ih _
      · simp
    · exact ih _

theorem observed_full (n : ℕ) (f : Finset (Finset G)) (l : List (Finset G))
    (s : Finset (Finset G)) (h : Scan.collect n f l s = some L) :
    observed n f l s = l := by
  induction l generalizing s with
  | nil => rfl
  | cons E es ih =>
    rw [Scan.collect] at h
    rw [observed]
    split_ifs at h ⊢ <;> first | contradiction | exact congrArg (List.cons E) (ih _ h)

noncomputable def rankReads (X : Finset G) (f : Finset (Finset G)) (j : ℕ) :=
  observed X.card f (addresses (visit X ∅ ∅ ∅ (some j))) ∅

theorem rank_reads_spec (X : Finset G) (f : Finset (Finset G)) (j : ℕ) :
    (rankReads X f j).Nodup ∧ ∀ E ∈ rankReads X f j, E ⊆ X ∧ E.card = j := by
  have hl := observed_sub X.card f (addresses (visit X ∅ ∅ ∅ (some j))) ∅
  obtain ⟨hu,he⟩ := rank_exact X (∅ : Finset G) ∅ ∅ j
  refine ⟨hu.sublist hl,?_⟩
  intro E hE
  have hh := List.mem_toFinset.mpr (hl.subset hE)
  rw [he] at hh
  exact Scan.mem_rank.mp hh

theorem read_unique (X : Finset G) (f : Finset (Finset G))
    (l : List ℕ) (h : l.Nodup) : (l.bind (rankReads X f)).Nodup := by
  induction l with
  | nil => simp
  | cons j l ih =>
    obtain ⟨hn,hu⟩ := List.nodup_cons.mp h
    change (rankReads X f j ++ l.bind (rankReads X f)).Nodup
    refine List.nodup_append.mpr ⟨(rank_reads_spec ..).1,ih hu,List.disjoint_left.mpr ?_⟩
    intro E he he'
    obtain ⟨i,hi,hE⟩ := List.mem_bind.mp he'
    have h1 := (rank_reads_spec _ _ _).2 E he
    have h2 := (rank_reads_spec _ _ _).2 E hE
    exact hn ((h2.2.symm.trans h1.2) ▸ hi)

noncomputable def initialReads (X : Finset G) (f : Finset (Finset G)) :=
  (used X f).bind (rankReads X f)

theorem initial_spec (hf : ∀ F ∈ f, F ⊆ X) :
    (initialReads X f).Nodup ∧ ∀ E ∈ initialReads X f, E ⊆ X := by
  refine ⟨read_unique X f _ (used_spec hf).1,?_⟩
  intro E he
  obtain ⟨j,_,hj⟩ := List.mem_bind.mp he
  exact ((rank_reads_spec _ _ _).2 E hj).1

theorem outside {P Q : Finset G} (hf : ∀ F ∈ f, F ⊆ X)
    (hp : P ∈ f) (hq : Q ∈ f) (he : E ∈ initialReads X f) :
    E.card ≤ P.card ∨ Q.card ≤ E.card := by
  obtain ⟨j,hj,hE⟩ := List.mem_bind.mp he
  have hh := (rank_reads_spec _ _ _).2 E hE
  rw [hh.2]
  rcases List.mem_append.mp hj with h|h
  · exact Or.inl (first_stop hf hp _ h)
  · rcases next_spec X f with h'|h'
    · simp [h'] at h
    rw [h'] at h
    have hs := attempts_stop hf true 0 _ (by omega) hq (Nat.zero_le _) _ h
    change X.card-j ≤ X.card-Q.card at hs
    have := card_le_card (hf Q hq)
    exact Or.inr (by omega)

noncomputable def finalReads (X A B T : Finset G) :=
  (addresses (visit X A B T none)).filter
    (fun E => decide (A.card < E.card ∧ E.card < X.card-B.card))

theorem final_spec (hv : Valid X A B T) :
    (finalReads X A B T).Nodup ∧ (finalReads X A B T).toFinset =
      X.powerset.filter (fun E => A.card < E.card ∧ E.card < X.card-B.card) := by
  obtain ⟨hu,he,_⟩ := full_exact hv
  refine ⟨hu.filter _,?_⟩
  ext E
  rw [finalReads,List.mem_toFinset,List.mem_filter,decide_eq_true_eq,
    ← List.mem_toFinset,he,mem_filter]

theorem read_once (hf : ∀ F ∈ f, F ⊆ X) (hv : Valid X A B T)
    (he : Scan.summary X f = (T.image (shift A),T.image (shift B))) :
    let l := initialReads X f ++ finalReads X A B T
    l.Nodup ∧ l.length ≤ 2^X.card := by
  obtain ⟨P,Q,hp,hq,_,ha,hb⟩ := Scan.thresholds hf hv he
  obtain ⟨h0,h1⟩ := initial_spec hf
  obtain ⟨h2,h3⟩ := final_spec hv
  have hn : (initialReads X f ++ finalReads X A B T).Nodup := by
    refine List.nodup_append.mpr ⟨h0,h2,List.disjoint_left.mpr ?_⟩
    intro E he he'
    have hh := outside hf hp.1 hq he
    have hc := List.mem_toFinset.mpr he'
    rw [h3,mem_filter] at hc
    omega
  refine ⟨hn,?_⟩
  dsimp only
  rw [← List.toFinset_card_of_nodup hn,← card_powerset]
  apply card_le_card
  intro E h
  rcases List.mem_append.mp (List.mem_toFinset.mp h) with h|h
  · exact mem_powerset.mpr (h1 _ h)
  · have hh := List.mem_toFinset.mpr h
    rw [h3] at hh
    exact (mem_filter.mp hh).1

end Grid.Recognition.DFS

