import Grid.TripartiteTotal

namespace Grid.Tripartite
open Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}

theorem rename_holds {m : ℕ} (e : ι ≃ Fin m) (t : Term ι) (x : Complexity.Image m) :
    Holds t (x ∘ e) ↔ Complexity.Holds (t ∘ e.symm) x := by
  constructor
  · intro h j c hj
    have hh := h (e.symm j) c hj
    simpa [Function.comp_def] using hh
  · intro h i c hi
    exact h (e i) c (by simpa [Function.comp_def] using hi)

theorem rename_total {m : ℕ} (e : ι ≃ Fin m) (P : Word ι → Prop) (k : ℕ) :
    TotalDNF P k ↔ Complexity.DNF (fun x => P (x ∘ e)) k := by
  constructor
  · rintro ⟨r, hr, t, ht⟩
    exact ⟨r, hr, fun i => t i ∘ e.symm, fun x =>
      (ht (x ∘ e)).trans (exists_congr fun j => rename_holds e (t j) x)⟩
  · rintro ⟨r, hr, t, ht⟩
    refine ⟨r, hr, fun i => t i ∘ e, ?_⟩
    intro x
    have same : (x ∘ e.symm) ∘ e = x := funext fun i => by simp [Function.comp_def]
    have h := ht (x ∘ e.symm)
    change P ((x ∘ e.symm) ∘ e) ↔ _ at h
    rw [same] at h
    refine h.trans (exists_congr fun j => ?_)
    have he := rename_holds e (t j ∘ e) (x ∘ e.symm)
    have eq : (t j ∘ e) ∘ e.symm = t j := funext fun i => by simp [Function.comp_def]
    rw [same, eq] at he
    exact he.symm

def outputWidth (n : ℕ) := 6 * codeWidth n + 2

theorem slot_card (n : ℕ) : Fintype.card (Guarded (Slots n)) = outputWidth n := by
  simp only [Guarded, Slots, Fintype.card_prod, Fintype.card_sum, Fintype.card_bool,
    Fintype.card_fin, outputWidth]
  ring

noncomputable def slotIndex (n : ℕ) : Guarded (Slots n) ≃ Fin (outputWidth n) :=
  (Fintype.equivFin _).trans (finCongr (slot_card n))

def UniverseCovered (sets : Finset (Finset (Fin n))) : Prop := ∀ v, ∃ S ∈ sets, v ∈ S

noncomputable def compactFunction (part : Fin n → Fin 3) (sets : Finset (Finset (Fin n))) :
    Complexity.FunctionOn (outputWidth n) :=
  fun x => total (positive (blockPoint part)) (allowed sets (edgeWord part)) (x ∘ slotIndex n)

noncomputable def compactBudget (part : Fin n → Fin 3) (sets : Finset (Finset (Fin n))) (k : ℕ) : ℕ :=
  k + holeCount (positive (blockPoint part)) (allowed sets (edgeWord part))

theorem covered_positives {part : Fin n → Fin 3} {sets : Finset (Finset (Fin n))}
    (hp : Partite part sets) (hc : UniverseCovered sets) (x : Word (Slots n))
    (hx : positive (blockPoint part) x) : allowed sets (edgeWord part) x := by
  obtain ⟨v, rfl⟩ := hx
  obtain ⟨S, hS, h⟩ := hc v
  exact ⟨S, hS, (incidence hp S hS v).mp h⟩

theorem compact_reduction {part : Fin n → Fin 3} {sets : Finset (Finset (Fin n))}
    (hp : Partite part sets) (hc : UniverseCovered sets) (k : ℕ) :
    CoverBudget sets k ↔ Complexity.DNF (compactFunction part sets) (compactBudget part sets k) := by
  exact (tripartite_partial hp k).trans
    ((gimpel_budget (covered_positives hp hc)).trans (rename_total _ _ _))

/-- The no-cover branch outputs an explicit constant-size no-instance. -/
noncomputable def output (part : Fin n → Fin 3) (sets : Finset (Finset (Fin n))) (k : ℕ) :
    Σ m : ℕ, Complexity.FunctionOn m × ℕ := by
  classical
  exact if UniverseCovered sets then
    ⟨outputWidth n, compactFunction part sets, compactBudget part sets k⟩
  else ⟨0, fun _ => True, 0⟩

theorem output_correct {part : Fin n → Fin 3} {sets : Finset (Finset (Fin n))}
    (hp : Partite part sets) (k : ℕ) :
    CoverBudget sets k ↔ Complexity.DNF (output part sets k).2.1 (output part sets k).2.2 := by
  classical
  unfold output
  by_cases hs : UniverseCovered sets
  · rw [if_pos hs]
    exact compact_reduction hp hs k
  · rw [if_neg hs]
    constructor
    · rintro ⟨O, hO, _, hc⟩
      exact (hs (fun v =>
        let ⟨S, hS, hv⟩ := hc v
        ⟨S, hO hS, hv⟩)).elim
    · rintro ⟨r, hr, t, ht⟩
      have e : r = 0 := Nat.eq_zero_of_le_zero hr
      subst r
      obtain ⟨i, _⟩ := (ht (fun _ => false)).mp trivial
      exact Fin.elim0 i

theorem output_table_bound (part : Fin n → Fin 3) (sets : Finset (Finset (Fin n))) (k : ℕ) :
    Fintype.card (Complexity.Image (output part sets k).1) ≤ 256 * (max 1 n)^6 := by
  classical
  unfold output
  split
  · rw [Complexity.table_card]
    by_cases hn : n = 0
    · subst n
      have hz : Nat.log2 0 = 0 := by decide
      norm_num [outputWidth, codeWidth, hz]
    · have hpos : 0 < n := Nat.pos_of_ne_zero hn
      simpa only [max_eq_right (Nat.one_le_of_lt hpos)] using compact_table_bound hpos
  · simp only [Complexity.table_card, pow_zero]
    have h : 0 < max 1 n := (Nat.zero_lt_succ 0).trans_le (le_max_left _ _)
    have hpow : 0 < (max 1 n) ^ 6 := pow_pos h _
    omega

theorem output_budget_bound (part : Fin n → Fin 3) (sets : Finset (Finset (Fin n))) (k : ℕ) :
    (output part sets k).2.2 ≤ k + 256 * (max 1 n)^6 := by
  classical
  unfold output
  by_cases hs : UniverseCovered sets
  · rw [if_pos hs]
    unfold compactBudget
    apply Nat.add_le_add_left
    have hole_bound : holeCount (positive (blockPoint part)) (allowed sets (edgeWord part))
        ≤ 2 ^ (6 * codeWidth n) := by
      unfold holeCount
      refine (Fintype.card_subtype_le _).trans_eq ?_
      simp only [Word, Slots, Fintype.card_fun, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
      congr 1
      ring
    apply hole_bound.trans
    have le : (2 : ℕ) ^ (6 * codeWidth n) ≤ 2 ^ (6 * codeWidth n + 2) :=
      pow_le_pow_right (by decide) (by omega)
    exact le.trans (by
      by_cases hn : n = 0
      · subst n
        have hz : Nat.log2 0 = 0 := by decide
        norm_num [codeWidth, hz]
      · have hpos : 0 < n := Nat.pos_of_ne_zero hn
        simpa only [max_eq_right (Nat.one_le_of_lt hpos)] using compact_table_bound hpos)
  · rw [if_neg hs]
    exact Nat.zero_le _

theorem output_row_search {part : Fin n → Fin 3} {sets : Finset (Finset (Fin n))}
    (hp : Partite part sets) (k : ℕ) (full : Bool) :
    CoverBudget sets k ↔
      Certificate.Dictionary (Complexity.Row.cells ((output part sets k).1 + 2)) full
        (Complexity.Row.rowTable (Complexity.guarded (output part sets k).2.1)) (output part sets k).2.2 :=
  (output_correct hp k).trans (Complexity.Row.finite_minDNF _ _ full).symm

end Grid.Tripartite
