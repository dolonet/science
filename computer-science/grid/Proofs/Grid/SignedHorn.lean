import Grid.ComplexityTests

/-! A bounded forward-chaining algorithm for Horn clauses, represented by
the terms that falsify them. Variables outside the chosen universe are false. -/

namespace Grid.SignedHorn
open Finset Succinct
open Isolation (Term)

variable {G : Type} [DecidableEq G] {X E F : Finset G} {C : Finset (Term G)}
variable {t : Term G} {x : G}

/-- A term falsifying a Horn clause specifies at most one negative variable. -/
def Horn (C : Finset (Term G)) : Prop := ∀ t ∈ C, t.neg.card ≤ 1

/-- A term falsifying a dual-Horn clause specifies at most one positive variable. -/
def DualHorn (C : Finset (Term G)) : Prop := ∀ t ∈ C, t.pos.card ≤ 1

def advance (X : Finset G) (C : Finset (Term G)) (E : Finset G) : Finset G :=
  E ∪ X.filter (fun a => ∃ t ∈ C, t.pos ⊆ E ∧ a ∈ t.neg)

theorem mem_advance : x ∈ advance X C E ↔ x ∈ E ∨
    x ∈ X ∧ ∃ t ∈ C, t.pos ⊆ E ∧ x ∈ t.neg := by
  simp [advance]

theorem advance_inflationary (X : Finset G) (C : Finset (Term G)) (E : Finset G) :
    E ⊆ advance X C E := subset_union_left _ _

theorem advance_subset (h : E ⊆ X) : advance X C E ⊆ X :=
  union_subset h (filter_subset _ _)

/-- Start at the empty assignment and perform one complete scan per round. -/
def closure (X : Finset G) (C : Finset (Term G)) : ℕ → Finset G
  | 0 => ∅
  | k+1 => advance X C (closure X C k)

theorem closure_subset (X : Finset G) (C : Finset (Term G)) (k : ℕ) :
    closure X C k ⊆ X := by
  induction k with
  | zero => exact empty_subset _
  | succ k ih => exact advance_subset ih

private theorem fixed_or_card (X : Finset G) (C : Finset (Term G)) (k : ℕ) :
    advance X C (closure X C k) = closure X C k ∨ k ≤ (closure X C k).card := by
  induction k with
  | zero => exact Or.inr (Nat.zero_le _)
  | succ k ih =>
    rcases ih with hf | hc
    · exact Or.inl (by simp only [closure,hf])
    · by_cases hf : advance X C (closure X C k) = closure X C k
      · exact Or.inl (by simp only [closure,hf])
      · have hlt : closure X C k ⊂ advance X C (closure X C k) :=
          Finset.ssubset_iff_subset_ne.mpr ⟨advance_inflationary _ _ _,Ne.symm hf⟩
        exact Or.inr (lt_of_le_of_lt hc (card_lt_card hlt))

/-- After |X| rounds, another scan cannot add a variable. -/
theorem closure_fixed (X : Finset G) (C : Finset (Term G)) :
    advance X C (closure X C X.card) = closure X C X.card := by
  rcases fixed_or_card X C X.card with h | h
  · exact h
  · apply (eq_of_subset_of_card_le (advance_inflationary X C _)
      ((card_le_card (advance_subset (closure_subset X C _))).trans h)).symm

/-- Every variable inferred by forward chaining is true in every model. -/
theorem closure_least (hC : Horn C) (hF : ∀ t ∈ C, ¬ t.holds F)
    (k : ℕ) : closure X C k ⊆ F := by
  induction k with
  | zero => exact empty_subset _
  | succ k ih =>
    intro a ha
    change a ∈ advance X C (closure X C k) at ha
    rcases mem_advance.mp ha with ha | ⟨_,t,ht,hpos,hneg⟩
    · exact ih ha
    · by_contra hn
      apply hF t ht
      refine ⟨hpos.trans ih,disjoint_left.mpr ?_⟩
      intro b hb hF'
      exact hn ((card_le_one.mp (hC t ht) b hb a hneg) ▸ hF')

/-- Check the fixed assignment against every clause. This final scan detects
empty-head clauses and heads fixed to false outside X. -/
def solve (X : Finset G) (C : Finset (Term G)) : Bool :=
  let E := closure X C X.card
  decide (∀ t ∈ C, ¬ (t.pos ⊆ E ∧ Disjoint t.neg E))

theorem solve_iff (hC : Horn C) : solve X C = true ↔ SatCNF X C := by
  simp only [solve,decide_eq_true_eq]
  change (∀ t ∈ C, ¬ t.holds (closure X C X.card)) ↔ SatCNF X C
  constructor
  · intro h
    exact ⟨closure X C X.card,closure_subset X C _,h⟩
  · rintro ⟨F,hF,h⟩ t ht ⟨hp,hn⟩
    have hleast := closure_least (X:=X) hC h X.card
    apply h t ht
    refine ⟨hp.trans hleast,disjoint_left.mpr ?_⟩
    intro a ha hFa
    have hstep : a ∈ advance X C (closure X C X.card) :=
      mem_advance.mpr (Or.inr ⟨hF hFa,t,ht,hp,ha⟩)
    rw [closure_fixed] at hstep
    exact disjoint_left.mp hn ha hstep

theorem solve_false (hC : Horn C) : solve X C = false ↔ ¬ SatCNF X C := by
  rw [← solve_iff hC, Bool.not_eq_true]

/-- Restrict to X and complement every variable. A term requiring a true
variable outside X is impossible. A false variable outside X is automatic. -/
def dual (X : Finset G) (C : Finset (Term G)) : Finset (Term G) :=
  (C.filter (fun t => t.pos ⊆ X)).image (fun t => ⟨t.neg ∩ X,t.pos⟩)

theorem dual_horn (hC : DualHorn C) : Horn (dual X C) := by
  intro t ht
  obtain ⟨u,hu,rfl⟩ := mem_image.mp ht
  exact hC u (mem_filter.mp hu).1

private theorem flip_holds (hE : E ⊆ X) (hpos : t.pos ⊆ X) :
    (⟨t.neg ∩ X,t.pos⟩ : Term G).holds (X \ E) ↔ t.holds E := by
  constructor
  · rintro ⟨hp,hn⟩
    refine ⟨fun a ha => ?_, disjoint_left.mpr ?_⟩
    · by_contra h
      exact disjoint_left.mp hn ha (mem_sdiff.mpr ⟨hpos ha,h⟩)
    · intro a ha he
      exact (mem_sdiff.mp (hp (mem_inter.mpr ⟨ha,hE he⟩))).2 he
  · rintro ⟨hp,hn⟩
    exact ⟨fun a ha => mem_sdiff.mpr ⟨(mem_inter.mp ha).2,disjoint_left.mp hn (mem_inter.mp ha).1⟩,
      disjoint_left.mpr (fun a ha he => (mem_sdiff.mp he).2 (hp ha))⟩

theorem dual_sat : SatCNF X (dual X C) ↔ SatCNF X C := by
  constructor
  · rintro ⟨E,hE,h⟩
    refine ⟨X \ E,sdiff_subset _ _,fun t ht hh => ?_⟩
    have hpos : t.pos ⊆ X := hh.1.trans (sdiff_subset _ _)
    have hmem : (⟨t.neg ∩ X,t.pos⟩ : Term G) ∈ dual X C :=
      mem_image.mpr ⟨t,mem_filter.mpr ⟨ht,hpos⟩,rfl⟩
    have he := (flip_holds (E:=X \ E) (sdiff_subset _ _) hpos).mpr hh
    rw [Finset.sdiff_sdiff_eq_self hE] at he
    exact h _ hmem he
  · rintro ⟨E,hE,h⟩
    refine ⟨X \ E,sdiff_subset _ _,fun t ht hh => ?_⟩
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ht
    obtain ⟨hC,hpos⟩ := mem_filter.mp hu
    exact h _ hC ((flip_holds hE hpos).mp hh)

def solveDual (X : Finset G) (C : Finset (Term G)) : Bool := solve X (dual X C)

theorem solveDual_iff (hC : DualHorn C) : solveDual X C = true ↔ SatCNF X C :=
  (solve_iff (dual_horn hC)).trans dual_sat

theorem solveDual_false (hC : DualHorn C) : solveDual X C = false ↔ ¬ SatCNF X C := by
  rw [← solveDual_iff hC, Bool.not_eq_true]

end Grid.SignedHorn
