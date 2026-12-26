import Grid.GreedyCoverFinal

namespace Grid.GreedyCover
variable {G : Type} [LinearOrderedAddCommGroup G]

abbrev RuleTable (G : Type) := Finset (Finset G)
abbrev TaggedRule (G : Type) := Description G × RuleTable G

/-- Cache the truth table next to each placed description, including duplicate tables. -/
def taggedRules (xs : List G) (b : Bool) : List (TaggedRule G) :=
  (descriptionList xs b).map (fun d => (d, evaluate xs.toFinset d))

/-- Find the first placed description with the requested truth table in the cache. -/
def recoverDescription (F : RuleTable G) : List (TaggedRule G) → Option (Description G)
  | [] => none
  | (d, T) :: C => if T = F then some d else recoverDescription F C

theorem recoverDescription_hit {F : RuleTable G} {C : List (TaggedRule G)} {d : Description G}
    (h : recoverDescription F C = some d) : (d, F) ∈ C := by
  induction C with
  | nil => simp [recoverDescription] at h
  | cons a C ih =>
    obtain ⟨d', T⟩ := a
    rw [recoverDescription] at h
    split at h
    · rename_i eq
      subst T
      obtain rfl := Option.some.inj h
      exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (ih h)

theorem recoverDescription_exists {F : RuleTable G} {C : List (TaggedRule G)}
    (h : ∃ d, (d, F) ∈ C) : ∃ d, recoverDescription F C = some d := by
  induction C with
  | nil =>
    obtain ⟨d, hd⟩ := h
    exact (List.not_mem_nil _ hd).elim
  | cons a C ih =>
    obtain ⟨d', T⟩ := a
    by_cases eq : T = F
    · exact ⟨d', by simp [recoverDescription, eq]⟩
    · have htail : ∃ d, (d, F) ∈ C := by
        obtain ⟨d, hd⟩ := h
        rcases List.mem_cons.mp hd with he | ht
        · exact (eq (congrArg Prod.snd he).symm).elim
        · exact ⟨d, ht⟩
      obtain ⟨d, hd⟩ := ih htail
      exact ⟨d, by simp [recoverDescription, eq, hd]⟩

/-- Serialize each table chosen by greedy selection through a cached preimage. -/
def restoreDescriptions (C : List (TaggedRule G)) (P : List (RuleTable G)) :
    List (Description G) :=
  P.filterMap (fun F => recoverDescription F C)

theorem restored_provenance {C : List (TaggedRule G)} {P : List (RuleTable G)} {d : Description G}
    (h : d ∈ restoreDescriptions C P) : ∃ F ∈ P, (d, F) ∈ C := by
  obtain ⟨F, hF, hr⟩ := (List.mem_filterMap _ _).mp h
  exact ⟨F, hF, recoverDescription_hit hr⟩

theorem restore_evaluation {X : Finset G} {C : List (TaggedRule G)} {P : List (RuleTable G)}
    (hCache : ∀ d F, (d, F) ∈ C → evaluate X d = F)
    (hPlan : ∀ F ∈ P, ∃ d, (d, F) ∈ C) :
    (restoreDescriptions C P).map (evaluate X) = P := by
  induction P with
  | nil => rfl
  | cons F P ih =>
    obtain ⟨d, hd⟩ := recoverDescription_exists (hPlan F (List.mem_cons_self ..))
    have ht := ih (fun F hF => hPlan F (List.mem_cons_of_mem _ hF))
    rw [restoreDescriptions, List.filterMap_cons, hd]
    change evaluate X d :: ((restoreDescriptions C P).map (evaluate X)) = F :: P
    rw [hCache d F (recoverDescription_hit hd), ht]

def cachedCandidates (C : List (TaggedRule G)) (U : RuleTable G) : List (RuleTable G) :=
  (C.map Prod.snd).filter fun F => decide (F ⊆ U)

theorem cachedCandidates_eq (xs : List G) (b : Bool) (U : RuleTable G) :
    cachedCandidates (taggedRules xs b) U = candidateList xs b U := by
  simp [cachedCandidates, taggedRules, candidateList, List.map_map, Function.comp_def]

/-- Gives actual executable search descriptions rather than just their evaluated tables. -/
def serializedPlan (xs : List G) (b : Bool) (U : RuleTable G) : List (Description G) :=
  if U = ∅ then [] else
    let C := taggedRules xs b
    restoreDescriptions C (run (cachedCandidates C U) U.card U)

theorem serialized_empty (xs : List G) (b : Bool) : serializedPlan xs b ∅ = [] := by
  simp [serializedPlan]

end Grid.GreedyCover
