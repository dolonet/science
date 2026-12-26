import Grid.ComplexityWords

/-!
# Appendix A. Traversal with a consumer

Execution recurses directly on the remaining cells. A leaf calls the
consumer. Failure discards subsequent branches. Correctness is proved
by relating this recursion to the leaf sequence of the trace.
-/

namespace Grid.Recognition.DFS
open Finset
variable {G : Type} [AddCommGroup G] [DecidableEq G] {β : Type}
variable {X E : Finset G} {f L : Finset (Finset G)}

abbrev Consumer (G β : Type) := Finset G → Finset G → β → Option β

def feed (sink : Consumer G β) : List (Finset G × Finset G) → β → Option β
  | [], b => some b
  | (E,S)::xs, b => (sink E S b).bind (feed sink xs)

theorem feed_append (sink : Consumer G β) (xs ys : List (Finset G × Finset G)) (b : β) :
    feed sink (xs ++ ys) b = (feed sink xs b).bind (feed sink ys) := by
  induction xs generalizing b with
  | nil => rfl
  | cons p xs ih =>
    obtain ⟨E,S⟩ := p
    rw [List.cons_append,feed,feed]
    cases sink E S b with
    | none => rfl
    | some c => exact ih c

def execute (A B T : Finset G) (goal : Option ℕ) (sink : Consumer G β) :
    List G → Finset G → Finset G → β → Option β
  | [], E, S, b => if keep goal E.card 0 then sink E S b else some b
  | i::l, E, S, b =>
    if keep goal E.card (l.length+1) then
      (execute A B T goal sink l E (S ∩ allow A B T i false) b).bind
        (execute A B T goal sink l (insert i E) (S ∩ allow A B T i true))
    else some b

theorem execute_eq (A B T : Finset G) (goal : Option ℕ) (sink : Consumer G β)
    (l : List G) (E S : Finset G) (b : β) :
    execute A B T goal sink l E S b = feed sink (run A B T goal l E S).leaves b := by
  induction l generalizing E S b with
  | nil =>
    rw [execute,run]
    split
    · rw [Trace.leaves,feed]
      cases sink E S b <;> rfl
    · rfl
  | cons i l ih =>
    rw [execute,run]
    split
    · rw [Trace.leaves,feed_append,ih]
      cases feed sink _ b with
      | none => rfl
      | some c => exact ih _ _ c
    · rfl

structure Buffer (G : Type) where
  hits : List (Finset G)
  used : ℕ

def Capacity (n : ℕ) (b : Buffer G) := b.used = b.hits.length ∧ b.used ≤ n

def record (n : ℕ) (f : Finset (Finset G)) : Consumer G (Buffer G) :=
  fun E _ b => if E ∈ f then
    if b.used < n then some ⟨E::b.hits,b.used+1⟩ else none
  else some b

theorem record_capacity (n : ℕ) (f : Finset (Finset G)) (E S : Finset G)
    {b c : Buffer G} (h : Capacity n b) (e : record n f E S b = some c) :
    Capacity n c := by
  unfold record at e
  split_ifs at e
  · have := Option.some.inj e
    subst c
    exact ⟨by simp [h.1],by simpa⟩
  · exact Option.some.inj e ▸ h

theorem feed_preserves (ok : β → Prop) (sink : Consumer G β)
    (hstep : ∀ E S b c, ok b → sink E S b = some c → ok c)
    (xs : List (Finset G × Finset G)) {b c : β} (h : ok b)
    (e : feed sink xs b = some c) : ok c := by
  induction xs generalizing b with
  | nil => exact Option.some.inj e ▸ h
  | cons p xs ih =>
    obtain ⟨E,S⟩ := p
    rw [feed] at e
    cases he : sink E S b with
    | none => simp [he] at e
    | some d => exact ih (hstep E S b d h he) (by simpa [he] using e)

def contents (b : Buffer G) := b.hits.toFinset

/-- Distinct rank addresses make a counter and a list sufficient.
The collector needs no dictionary lookup for an accepted support. -/
theorem record_eq (n : ℕ) (f : Finset (Finset G))
    (xs : List (Finset G × Finset G)) (b : Buffer G) (h : Capacity n b)
    (hu : ((xs.map Prod.fst) ++ b.hits).Nodup) :
    (feed (record n f) xs b).map contents =
      Scan.collect n f (xs.map Prod.fst) (contents b) := by
  induction xs generalizing b with
  | nil =>
    have hn : (contents b).card ≤ n :=
      (List.toFinset_card_le _).trans (h.1 ▸ h.2)
    simp [feed,Scan.collect,hn]
  | cons p xs ih =>
    obtain ⟨E,S⟩ := p
    simp only [List.map_cons,List.cons_append] at hu
    obtain ⟨he,hrest⟩ := List.nodup_cons.mp hu
    obtain ⟨hn,hb,hd⟩ := List.nodup_append.mp hrest
    simp only [List.mem_append,not_or] at he
    have hc : (insert E (contents b)).card = b.used+1 := by
      rw [contents,card_insert_of_not_mem (by simpa using he.2),
        List.toFinset_card_of_nodup hb,h.1]
    simp only [feed,List.map_cons,Scan.collect,record,hc]
    by_cases hm : E ∈ f
    · rw [if_pos hm,if_pos hm]
      by_cases hl : b.used < n
      · rw [if_pos hl,if_pos (show b.used+1 ≤ n from hl)]
        have hn' : (xs.map Prod.fst ++ E::b.hits).Nodup := by
          refine List.nodup_append.mpr ⟨hn,List.nodup_cons.mpr ⟨he.2,hb⟩,
            List.disjoint_left.mpr ?_⟩
          intro D hD hD'
          rcases List.mem_cons.mp hD' with rfl|hD'
          · exact he.1 hD
          · exact List.disjoint_left.mp hd hD hD'
        have e := ih ⟨E::b.hits,b.used+1⟩ ⟨by simp [h.1],hl⟩ hn'
        simpa [contents] using e
      · rw [if_neg hl,if_neg (show ¬ b.used+1 ≤ n from hl)]
        rfl
    · rw [if_neg hm,if_neg hm]
      exact ih b h hrest

noncomputable def rankExec (X : Finset G) (f : Finset (Finset G)) (j : ℕ) :=
  (execute ∅ ∅ ∅ (some j) (record X.card f) X.toList ∅ ∅ ⟨[],0⟩).map contents

theorem rankExec_eq (X : Finset G) (f : Finset (Finset G)) (rev : Bool) (k : ℕ) :
    rankExec X f (rank X.card rev k) = readRank X f rev k := by
  rw [rankExec,execute_eq,record_eq]
  · simp [readRank,stream,addresses,visit,contents]
  · exact ⟨rfl,Nat.zero_le _⟩
  · simpa [visit,addresses] using
      (rank_exact X (∅ : Finset G) ∅ ∅ (rank X.card rev k)).1

def inspect (p q : ℕ) (f : Finset (Finset G)) : Consumer G Unit :=
  fun E S _ => if p < E.card ∧ E.card < q then
    if E ∈ f ↔ S.Nonempty then some () else none
  else some ()

theorem inspect_eq (p q : ℕ) (f : Finset (Finset G)) (xs : List (Finset G × Finset G)) :
    feed (inspect p q f) xs () = some () ↔
      ∀ E S, (E,S) ∈ xs → p < E.card → E.card < q → (E ∈ f ↔ S.Nonempty) := by
  induction xs with
  | nil => simp [feed]
  | cons x xs ih =>
    obtain ⟨E,S⟩ := x
    have he : (∀ F V, (F,V) ∈ (E,S)::xs → p < F.card → F.card < q → (F ∈ f ↔ V.Nonempty))
        ↔ (p < E.card → E.card < q → (E ∈ f ↔ S.Nonempty)) ∧
          (∀ F V, (F,V) ∈ xs → p < F.card → F.card < q → (F ∈ f ↔ V.Nonempty)) := by
      constructor
      · intro h
        exact ⟨h E S (List.mem_cons_self ..),fun _ _ h' => h _ _ (List.mem_cons_of_mem _ h')⟩
      · rintro ⟨ha,hb⟩ F V h
        rcases List.mem_cons.mp h with e|h
        · rw [Prod.mk.injEq] at e
          obtain ⟨rfl,rfl⟩ := e
          exact ha
        · exact hb _ _ h
    rw [he,← ih,feed]
    by_cases h : p < E.card ∧ E.card < q
    · by_cases ht : E ∈ f ↔ S.Nonempty <;> simp [inspect,h,ht,h.1,h.2]
    · have hh : p < E.card → ¬ E.card < q := fun hp hq => h ⟨hp,hq⟩
      simp [inspect,h,hh]
      exact fun _ hp hq => (hh hp hq).elim

theorem compare_exec (X A B T : Finset G) (f : Finset (Finset G)) :
    execute A B T none (inspect A.card (X.card-B.card) f) X.toList ∅ T () = some () ↔
      compare X f A B T := by
  rw [execute_eq,inspect_eq]
  rfl

end Grid.Recognition.DFS

