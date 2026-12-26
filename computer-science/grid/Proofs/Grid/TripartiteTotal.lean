import Grid.TripartiteParity

namespace Grid.Tripartite
open Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def TotalDNF (P : Word ι → Prop) (k : ℕ) : Prop :=
  ∃ r ≤ k, ∃ t : Fin r → Term ι, ∀ x, P x ↔ ∃ j, Holds (t j) x

noncomputable def holeCount (P A : Word ι → Prop) : ℕ := by
  classical
  exact Fintype.card {x // Hole P A x}

theorem upper_guarded {P A : Word ι → Prop} {k : ℕ} (h : PartialDNF P A k) :
    TotalDNF (total P A) (k + holeCount P A) := by
  classical
  obtain ⟨r, hr, f, hf⟩ := h
  let V := Fin r ⊕ {x // Hole P A x}
  let e := Fintype.equivFin V
  let g : V → Term (Guarded ι) := Sum.elim (fun i => guardTerm (f i)) (fun x => holeTerm x.val)
  refine ⟨Fintype.card V, ?_, fun i => g (e.symm i), ?_⟩
  · simp only [V, Fintype.card_sum, Fintype.card_fin, holeCount]
    omega
  · intro y
    have find (i : V) (h : Holds (g i) y) : ∃ j, Holds (g (e.symm j)) y := by
      exact ⟨e i, by rw [e.symm_apply_apply]; exact h⟩
    constructor
    · rintro (⟨ha, hl, hr⟩ | ⟨hh, hl, hr⟩)
      · by_cases hp : P (inside y)
        · obtain ⟨i, hi⟩ := (hf _).1 hp
          exact find (Sum.inl i) (holds_guardTerm.mpr ⟨hi, hl, hr⟩)
        · have hb : y (.inr (!parity (inside y))) = true := by
            cases h : parity (inside y)
            · simpa [h] using hr
            · simpa [h] using hl
          exact find (Sum.inr ⟨inside y, ha, hp⟩) (holds_holeTerm.mpr ⟨rfl, hb⟩)
      · have hb : y (.inr (!parity (inside y))) = true := by
          cases h : parity (inside y)
          · simpa [h] using hr
          · simpa [h] using hl
        exact find (Sum.inr ⟨inside y, hh⟩) (holds_holeTerm.mpr ⟨rfl, hb⟩)
    · rintro ⟨j, hj⟩
      dsimp only at hj
      cases h : e.symm j with
      | inl i =>
        rw [h] at hj
        have hg := holds_guardTerm.mp hj
        exact Or.inl ⟨(hf _).2 ⟨i, hg.1⟩, hg.2⟩
      | inr x =>
        rw [h] at hj
        exact holeTerm_sound x.property hj

theorem lower_guarded {P A : Word ι → Prop} {k : ℕ} (hPA : ∀ x, P x → A x)
    (h : TotalDNF (total P A) (k + holeCount P A)) :
    PartialDNF P A k := by
  classical
  obtain ⟨r, hr, t, ht⟩ := h
  let Holes := {x // Hole P A x}
  let Hits := {i : Fin r // ∃ x, P x ∧ Holds (t i) (solid x)}
  have picked (x : Holes) : ∃ i, Holds (t i) (special x.val) :=
    (ht _).mp ((special_total P A x.val).mpr x.property)
  choose pick hpick using picked
  have determines (x : Holes) (y : Word (Guarded ι)) (hy : Holds (t (pick x)) y) :
      inside y = x.val :=
    funext fun i => hy (.inl i) _ (special_forces_input (fun z hz => (ht z).mpr ⟨pick x, hz⟩)
      (hpick x) i)
  have noHit (x : Holes) (i : Hits) : pick x ≠ i.val := by
    intro he
    obtain ⟨y, hyP, hy⟩ := i.property
    have hx : inside (solid y) = x.val := determines x _ (he.symm ▸ hy)
    exact x.property.2 (hx ▸ hyP)
  let embed : Holes ⊕ Hits → Fin r := Sum.elim pick Subtype.val
  have hinj : Function.Injective embed := by
    rintro (x | i) (y | j) e
    · change pick x = pick y at e
      have eq := determines x (special y.val) (e.symm ▸ hpick y)
      exact congrArg Sum.inl (Subtype.ext eq.symm)
    · exact (noHit x j e).elim
    · exact (noHit y i e.symm).elim
    · exact congrArg Sum.inr (Subtype.ext e)
  have bound := Fintype.card_le_of_injective embed hinj
  rw [Fintype.card_sum, Fintype.card_fin] at bound
  change holeCount P A + Fintype.card Hits ≤ r at bound
  let e := Fintype.equivFin Hits
  refine ⟨Fintype.card Hits, by omega, fun j i => t (e.symm j).val (.inl i), ?_⟩
  intro x
  constructor
  · intro hx
    obtain ⟨i, hi⟩ := (ht _).mp ((solid_total P A x).mpr (hPA x hx))
    refine ⟨e ⟨i, x, hx, hi⟩, ?_⟩
    dsimp only
    rw [e.symm_apply_apply]
    exact fun j c hj => hi (.inl j) c hj
  · rintro ⟨j, hj⟩
    obtain ⟨y, _, hy⟩ := (e.symm j).property
    apply (solid_total P A x).mp
    apply (ht _).mpr
    refine ⟨(e.symm j).val, ?_⟩
    intro i c hi
    cases i with
    | inl i => exact hj i c hi
    | inr i => exact hy (.inr i) c hi

/-- Allender et al., Lemma 3.3, in budget form. The offset is one term per hole. -/
theorem gimpel_budget {P A : Word ι → Prop} {k : ℕ} (hPA : ∀ x, P x → A x) :
    PartialDNF P A k ↔ TotalDNF (total P A) (k + holeCount P A) :=
  ⟨upper_guarded, lower_guarded hPA⟩

end Grid.Tripartite
