import FreshColumn

open FiniteDimensional

namespace Andreev.Bit

variable {F V C B : Type} [Field F] [AddCommGroup V] [Module F V]

/-- A finite enumeration of the selected columns records both independence invariants. -/
private structure FreshPrefix (F : Type) [Field F] [Module F V]
    (den : C → B) (col : C → V) (s : C → Prop) (n : ℕ) where
  index : Fin n → C
  selected : ∀ a, s a ↔ a ∈ Set.range index
  distinct : Function.Injective (den ∘ index)
  independent : LinearIndependent F (col ∘ index)

private theorem FreshPrefix.columnRange {den : C → B} {col : C → V} {s : C → Prop}
    {n : ℕ} (p : FreshPrefix F den col s n) :
    Set.range (fun a : {c // s c} => col a.val) = Set.range (col ∘ p.index) := by
  ext v
  constructor
  · rintro ⟨⟨a, ha⟩, rfl⟩
    obtain ⟨i, rfl⟩ := (p.selected a).mp ha
    exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨⟨p.index i, (p.selected _).mpr ⟨i, rfl⟩⟩, rfl⟩

private theorem FreshPrefix.existsFresh [FiniteDimensional F V]
    {den : C → B} {col : C → V} {s : C → Prop} {n : ℕ}
    (p : FreshPrefix F den col s n) (U : Submodule F V) (hn : n < finrank F U)
    (h : ∀ S : Finset B, S.card < finrank F U →
      Submodule.span F (col '' {a | den a ∉ S}) = U) :
    ∃ a, freshColumn F den col s a := by
  classical
  let S : Finset B := Finset.univ.image (den ∘ p.index)
  have hc : S.card ≤ n := by
    calc
      S.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_image_le
      _ = n := by simp
  let W := Submodule.span F (Set.range (col ∘ p.index))
  have hd : finrank F W = n := by
    simpa only [W, Fintype.card_fin] using finrank_span_eq_card p.independent
  by_contra hnone
  have hle : U ≤ W := by
    rw [← h S (hc.trans_lt hn)]
    apply Submodule.span_le.mpr
    rintro _ ⟨a, ha, rfl⟩
    by_contra haw
    apply hnone
    refine ⟨a, ?_, ?_⟩
    · rintro ⟨b, hb, hba⟩
      obtain ⟨i, rfl⟩ := (p.selected b).mp hb
      exact ha (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hba⟩)
    · rw [p.columnRange]
      exact haw
  exact (not_le_of_gt hn) (hd ▸ Submodule.finrank_mono hle)

private def FreshPrefix.extend {den : C → B} {col : C → V} {s t : C → Prop} {n : ℕ}
    (p : FreshPrefix F den col s n) {a : C} (ha : freshColumn F den col s a)
    (ht : ∀ b, t b ↔ s b ∨ b = a) : FreshPrefix F den col t (n + 1) := by
  refine ⟨Fin.cons a p.index, ?_, ?_, ?_⟩
  · intro b
    rw [ht, p.selected, Fin.range_cons, Set.mem_insert_iff, or_comm]
  · rw [Fin.comp_cons, Fin.cons_injective_iff]
    refine ⟨?_, p.distinct⟩
    rintro ⟨i, hi⟩
    exact ha.1 ⟨p.index i, (p.selected _).mpr ⟨i, rfl⟩, hi⟩
  · rw [Fin.comp_cons]
    apply p.independent.fin_cons
    simpa only [p.columnRange] using ha.2

private theorem FreshPrefix.terminal [FiniteDimensional F V]
    {den : C → B} {col : C → V} {s : C → Prop} (U : Submodule F V)
    (p : FreshPrefix F den col s (finrank F U))
    (h : ∀ S : Finset B, S.card < finrank F U →
      Submodule.span F (col '' {a | den a ∉ S}) = U) :
    Function.Injective (fun a : {c // s c} => den a.val) ∧
      LinearIndependent F (fun a : {c // s c} => col a.val) ∧
      Submodule.span F (Set.range (fun a : {c // s c} => col a.val)) = U := by
  classical
  let e : Fin (finrank F U) → {c // s c} :=
    fun i => ⟨p.index i, (p.selected _).mpr ⟨i, rfl⟩⟩
  have he : Function.Bijective e := by
    constructor
    · intro i j hij
      exact p.distinct (congrArg (fun a : {c // s c} => den a.val) hij)
    · rintro ⟨a, ha⟩
      obtain ⟨i, rfl⟩ := (p.selected a).mp ha
      exact ⟨i, rfl⟩
  refine ⟨?_, (linearIndependent_equiv (Equiv.ofBijective e he)).mp p.independent, ?_⟩
  · intro a b hab
    obtain ⟨i, rfl⟩ := he.2 a
    obtain ⟨j, rfl⟩ := he.2 b
    exact congrArg e (p.distinct hab)
  · rw [p.columnRange]
    apply eq_of_le_of_finrank_eq
    · apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      have hall : Submodule.span F (col '' {a | den a ∉ (∅ : Finset B)}) = U :=
        h ∅ (by simpa using Nat.zero_lt_of_lt i.isLt)
      have hi : col (p.index i) ∈ Submodule.span F
          (col '' {a | den a ∉ (∅ : Finset B)}) :=
        Submodule.subset_span ⟨p.index i, by simp, rfl⟩
      exact hall ▸ hi
    · simpa only [Fintype.card_fin] using finrank_span_eq_card p.independent

/-- Select the first eligible column each time, stopping with a basis after
as many selections as the dimension of the target subspace. -/
theorem fresh_sequence {F V C B : Type} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (f : Numbering C) (U : Submodule F V) (den : C → B)
    (col : C → V) (h : ∀ S : Finset B, S.card < finrank F U →
      Submodule.span F (col '' {a | den a ∉ S}) = U) :
    ∃ s : ℕ → C → Prop, (∀ a, ¬s 0 a) ∧
      (∀ j < finrank F U, ∃ ex : ∃ a, freshColumn F den col (s j) a,
        ∀ a, s (j + 1) a ↔ s j a ∨ a = f.first (freshColumn F den col (s j)) ex) ∧
      Function.Injective (fun a : {c // s (finrank F U) c} => den a.val) ∧
      LinearIndependent F (fun a : {c // s (finrank F U) c} => col a.val) ∧
      Submodule.span F (Set.range (fun a : {c // s (finrank F U) c} => col a.val)) = U := by
  classical
  let s : ℕ → C → Prop := Nat.rec (fun _ => False) fun _ t =>
    if ex : ∃ a, freshColumn F den col t a then
      fun a => t a ∨ a = f.first (freshColumn F den col t) ex
    else t
  have step (j : ℕ) (ex : ∃ a, freshColumn F den col (s j) a) (a : C) :
      s (j + 1) a ↔ s j a ∨ a = f.first (freshColumn F den col (s j)) ex := by
    change (if ex' : ∃ b, freshColumn F den col (s j) b then
      (fun b => s j b ∨ b = f.first (freshColumn F den col (s j)) ex') else s j) a ↔ _
    rw [dif_pos ex]
  have prefixes (n : ℕ) (hn : n ≤ finrank F U) : Nonempty (FreshPrefix F den col (s n) n) := by
    induction n with
    | zero =>
      refine ⟨⟨Fin.elim0, ?_, fun i => Fin.elim0 i, linearIndependent_empty_type⟩⟩
      intro a
      exact ⟨False.elim, fun ⟨i, _⟩ => Fin.elim0 i⟩
    | succ n ih =>
      have hnlt : n < finrank F U := hn
      obtain ⟨p⟩ := ih hnlt.le
      have ex := p.existsFresh U hnlt h
      exact ⟨p.extend (f.first_spec _ ex) (step n ex)⟩
  obtain ⟨last⟩ := prefixes (finrank F U) le_rfl
  refine ⟨s, fun _ hs => hs, ?_, last.terminal U h⟩
  intro j hj
  obtain ⟨p⟩ := prefixes j hj.le
  exact ⟨p.existsFresh U hj h, step j _⟩

#print axioms fresh_sequence

end Andreev.Bit
