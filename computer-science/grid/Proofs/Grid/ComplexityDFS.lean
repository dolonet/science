import Grid.ComplexityLayerScan

/-!
# Appendix A. Prefix traversal and simultaneous shift masks

A trace records the mathematical output of a depth-first traversal. A fork
visits the false child first. The list of leaves describes the stream of
answers, so its concatenations occur in the specification of the stream.
The peak recurrence counts the path retained in depth-first execution.
-/

namespace Grid.Recognition.DFS
open Finset
variable {G : Type} [AddCommGroup G] [DecidableEq G]
variable {A B T X E F S V : Finset G} {i : G} {l : List G}

inductive Trace (G : Type)
  | skip
  | leaf (support shifts : Finset G)
  | fork (left right : Trace G)

namespace Trace

def leaves : Trace G → List (Finset G × Finset G)
  | .skip => []
  | .leaf E S => [(E,S)]
  | .fork a b => leaves a ++ leaves b

def retained : Trace G → ℕ
  | .skip => 0
  | .leaf _ _ => 1
  | .fork a b => retained a + retained b + 1

def calls : Trace G → ℕ
  | .skip => 1
  | .leaf _ _ => 1
  | .fork a b => calls a + calls b + 1

def peak : Trace G → ℕ
  | .skip => 1
  | .leaf _ _ => 1
  | .fork a b => max (peak a) (peak b) + 1

theorem call_bound (t : Trace G) : t.calls ≤ 2*t.retained+1 := by
  induction t with
  | skip | leaf => simp [calls,retained]
  | fork a b ha hb =>
    rw [calls,retained]
    omega

end Trace

def allow (A B T : Finset G) (i : G) (b : Bool) :=
  if b then T.filter (fun v => i ∉ shift B v) else T.filter (fun v => i ∉ shift A v)

def keep (goal : Option ℕ) (w r : ℕ) : Bool :=
  match goal with
  | none => true
  | some k => decide (w ≤ k ∧ k ≤ w+r)

def run (A B T : Finset G) (goal : Option ℕ) :
    List G → Finset G → Finset G → Trace G
  | [], E, S =>
    if keep goal E.card 0 then .leaf E S else .skip
  | i::l, E, S =>
    if keep goal E.card (l.length+1) then
      .fork (run A B T goal l E (S ∩ allow A B T i false))
        (run A B T goal l (insert i E) (S ∩ allow A B T i true))
    else .skip

def Available (l : List G) (E : Finset G) := l.Nodup ∧ ∀ i ∈ l, i ∉ E

def Extends (l : List G) (E F : Finset G) : Prop :=
  E ⊆ F ∧ F ⊆ E ∪ l.toFinset

def Target (goal : Option ℕ) (F : Finset G) : Prop := goal = none ∨ goal = some F.card

theorem keep_ext (goal : Option ℕ) (h : Extends l E F) (ht : Target goal F) :
    keep goal E.card l.length = true := by
  have hh := (card_le_card h.2).trans (card_union_le _ _)
  have hc := hh.trans (Nat.add_le_add_left (List.toFinset_card_le l) _)
  rcases ht with rfl|rfl
  · rfl
  · exact decide_eq_true ⟨card_le_card h.1,hc⟩

theorem available_split (h : Available (i::l) E) :
    i ∉ E ∧ i ∉ l ∧ Available l E ∧ Available l (insert i E) := by
  obtain ⟨hn,hs⟩ := h
  obtain ⟨hi,hl⟩ := List.nodup_cons.mp hn
  have h' : ∀ j ∈ l, j ∉ E := fun _ h => hs _ (List.mem_cons_of_mem _ h)
  refine ⟨hs i (List.mem_cons_self ..),hi,⟨hl,h'⟩,hl,?_⟩
  intro j hj h
  rcases mem_insert.mp h with rfl|he
  · exact hi hj
  · exact h' _ hj he

theorem extend_false (h : Extends l E F) (hi : i ∉ E) (hl : i ∉ l) :
    Extends (i::l) E F ∧ i ∉ F := by
  refine ⟨⟨h.1,h.2.trans ?_⟩,?_⟩
  · rw [List.toFinset_cons]
    exact union_subset_union Subset.rfl (subset_insert ..)
  · intro he
    rcases mem_union.mp (h.2 he) with h|h
    · exact hi h
    · exact hl (List.mem_toFinset.mp h)

theorem extend_true (h : Extends l (insert i E) F) :
    Extends (i::l) E F ∧ i ∈ F := by
  refine ⟨⟨(subset_insert ..).trans h.1,?_⟩,h.1 (mem_insert_self ..)⟩
  rw [List.toFinset_cons,union_insert,← insert_union]
  exact h.2

theorem extend_cases (h : Extends (i::l) E F) :
    (Extends l E F ∧ i ∉ F) ∨ (Extends l (insert i E) F ∧ i ∈ F) := by
  obtain ⟨ha,hb⟩ := h
  rw [List.toFinset_cons,union_insert] at hb
  by_cases hi : i ∈ F
  · exact Or.inr ⟨⟨insert_subset_iff.mpr ⟨hi,ha⟩,by rw [insert_union]; exact hb⟩,hi⟩
  · refine Or.inl ⟨⟨ha,?_⟩,hi⟩
    intro x hx
    exact (mem_insert.mp (hb hx)).resolve_left (fun h => hi (h ▸ hx))

theorem survivor_step (A B : Finset G) (hs : S ⊆ T) (F : Finset G) (l : List G)
    (i : G) (b : Bool) (hc : i ∈ F ↔ b = true) :
    survivors A B (S ∩ allow A B T i b) F l = survivors A B S F (i::l) := by
  ext v
  rw [survivors_iff,survivors_iff,mem_inter]
  have hw : v ∈ S ∧ v ∈ allow A B T i b ↔ v ∈ S ∧ testsBit A B F i v := by
    apply and_congr_right
    intro hv
    cases b <;> simp [allow,testsBit,hc,hs hv]
  rw [hw]
  simp only [List.mem_cons,or_imp,forall_and,forall_eq,and_assoc]

theorem leaf_spec (A B : Finset G) (goal : Option ℕ) (hl : Available l E) (hs : S ⊆ T) :
    (F,V) ∈ (run A B T goal l E S).leaves ↔
      Extends l E F ∧ Target goal F ∧ V = survivors A B S F l := by
  induction l generalizing E S with
  | nil =>
    have he : Extends [] E F ↔ F = E := by
      simp only [Extends,List.toFinset_nil,union_empty]
      exact ⟨fun h => Subset.antisymm h.2 h.1,fun e => ⟨e.ge,e.le⟩⟩
    rw [he,run]
    by_cases h : F = E
    · subst F
      cases goal with
      | none => simp [keep,Trace.leaves,Target,survivors]
      | some k =>
        by_cases hh : k = E.card
        · simp [hh,keep,Trace.leaves,Target,survivors]
        · have hn : ¬ (E.card ≤ k ∧ k ≤ E.card) := by omega
          simp [hh,keep,hn,Trace.leaves,Target]
    · split <;> simp [Trace.leaves,h]
  | cons i l ih =>
    obtain ⟨hi,hil,h0,h1⟩ := available_split hl
    have low := ih h0 (show S ∩ allow A B T i false ⊆ T from (inter_subset_left ..).trans hs)
    have high := ih h1 (show S ∩ allow A B T i true ⊆ T from (inter_subset_left ..).trans hs)
    rw [run]
    split
    · rw [Trace.leaves,List.mem_append,low,high]
      constructor
      · rintro (⟨he,ht,hv⟩|⟨he,ht,hv⟩)
        · obtain ⟨he',hn⟩ := extend_false he hi hil
          exact ⟨he',ht,hv.trans (survivor_step A B hs F l _ _ (by simp [hn]))⟩
        · obtain ⟨he',hn⟩ := extend_true he
          exact ⟨he',ht,hv.trans (survivor_step A B hs F l _ _ (by simp [hn]))⟩
      · rintro ⟨he,ht,hv⟩
        rcases extend_cases he with ⟨h,hn⟩|⟨h,hn⟩
        · exact Or.inl ⟨h,ht,hv.trans (survivor_step A B hs F l _ _ (by simp [hn])).symm⟩
        · exact Or.inr ⟨h,ht,hv.trans (survivor_step A B hs F l _ _ (by simp [hn])).symm⟩
    · rename_i h
      rw [Trace.leaves]
      exact iff_of_false (by simp) (fun hh => h (keep_ext goal hh.1 hh.2.1))


def addresses (t : Trace G) := t.leaves.map Prod.fst

theorem mem_addresses (A B : Finset G) (goal : Option ℕ) (hl : Available l E) (hs : S ⊆ T) :
    F ∈ addresses (run A B T goal l E S) ↔ Extends l E F ∧ Target goal F := by
  constructor
  · intro hm
    obtain ⟨⟨F,V⟩,hh,rfl⟩ := List.mem_map.mp hm
    have hc := (leaf_spec A B goal hl hs).mp hh
    exact ⟨hc.1,hc.2.1⟩
  · rintro ⟨he,ht⟩
    exact List.mem_map.mpr ⟨_,(leaf_spec A B goal hl hs).mpr ⟨he,ht,rfl⟩,rfl⟩

theorem unique (A B : Finset G) (goal : Option ℕ) (hl : Available l E) (hs : S ⊆ T) :
    (addresses (run A B T goal l E S)).Nodup := by
  induction l generalizing E S with
  | nil => rw [run]; split <;> simp [addresses,Trace.leaves]
  | cons i l ih =>
    obtain ⟨hi,hil,h0,h1⟩ := available_split hl
    have hs0 : S ∩ allow A B T i false ⊆ T := (inter_subset_left ..).trans hs
    have hs1 : S ∩ allow A B T i true ⊆ T := (inter_subset_left ..).trans hs
    rw [run]
    split
    · rw [addresses,Trace.leaves,List.map_append,List.nodup_append]
      refine ⟨ih h0 hs0,ih h1 hs1,List.disjoint_left.mpr ?_⟩
      intro F hf hg
      exact (extend_false ((mem_addresses A B goal h0 hs0).mp hf).1 hi hil).2
        (extend_true ((mem_addresses A B goal h1 hs1).mp hg).1).2
    · simp [addresses,Trace.leaves]

theorem start (X : Finset G) : Available X.toList ∅ :=
  ⟨nodup_toList _,fun _ _ => not_mem_empty _⟩

noncomputable def visit (X A B T : Finset G) (goal : Option ℕ) :=
  run A B T goal X.toList ∅ T

theorem rank_exact (X A B T : Finset G) (k : ℕ) :
    let l := addresses (visit X A B T (some k))
    l.Nodup ∧ l.toFinset = Scan.rankSet X card k := by
  refine ⟨unique A B _ (start X) Subset.rfl,?_⟩
  ext E
  rw [List.mem_toFinset,visit,mem_addresses A B _ (start X) Subset.rfl,Scan.mem_rank]
  simp [Extends,Target,eq_comm]

theorem full_exact (h : Valid X A B T) :
    let t := visit X A B T none
    (addresses t).Nodup ∧ (addresses t).toFinset = X.powerset ∧
    ∀ E S, (E,S) ∈ t.leaves → (S.Nonempty ↔ Grid.Search A B T E) := by
  refine ⟨unique A B _ (start X) Subset.rfl,?_,?_⟩
  · ext E
    rw [List.mem_toFinset,visit,mem_addresses A B _ (start X) Subset.rfl]
    simp [Extends,Target]
  · intro E S hs
    have hh := (leaf_spec A B none (start X) (Subset.rfl : T ⊆ T)).mp hs
    rw [hh.2.2,survivors_final h]

end Grid.Recognition.DFS

