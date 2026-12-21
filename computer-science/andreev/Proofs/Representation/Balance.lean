import MeetSpec

namespace Andreev.Word

open scoped BigOperators

variable {X : Type} [DecidableEq X]

def fiber (T : Finset X) (f : X → X) (t : X) : Finset X :=
  T.filter fun z => f z = t

private def saturated (C T : Finset X) (f : X → X) : Finset X :=
  C.filter fun t => 16 ≤ (fiber T f t).card

private theorem saturated_card (C T : Finset X) (f : X → X) :
    16 * (saturated C T f).card ≤ T.card := by
  let B := saturated C T f
  calc
    16 * B.card = ∑ _t ∈ B, (16 : ℕ) := by simp [Nat.mul_comm]
    _ ≤ ∑ t ∈ B, (fiber T f t).card :=
      Finset.sum_le_sum fun _ ht => (Finset.mem_filter.mp ht).2
    _ = (T.filter fun z => f z ∈ B).card :=
      Finset.sum_card_fiberwise_eq_card_filter T B f
    _ ≤ T.card := Finset.card_le_card (Finset.filter_subset _ _)

-- Count earlier neighbors together with the edge being inserted.
theorem earlier_card_lt (S T : Finset X) (p : X) (w : X → ℕ) (d : ℕ)
    (hsub : insert p T ⊆ S) (hp : p ∉ T)
    (hw : ∀ z ∈ insert p T, 0 < w z ∧ w z ≤ d)
    (hs : ∑ z ∈ S, (↑(w z) : ℝ)⁻¹ ≤ 8) :
    T.card < 8 * d := by
  have hw' : ∀ z ∈ insert p T, (1 : ℝ) ≤ (d : ℝ) * (↑(w z) : ℝ)⁻¹ := by
    intro z hz
    obtain ⟨hpos, hle⟩ := hw z hz
    have hpos' : (0 : ℝ) < (w z : ℝ) := by exact_mod_cast hpos
    rw [← div_eq_mul_inv, le_div_iff hpos', one_mul]
    exact_mod_cast hle
  have hcard : ((insert p T).card : ℝ) ≤ 8 * (d : ℝ) := calc
    ((insert p T).card : ℝ) = ∑ _z ∈ insert p T, (1 : ℝ) := by simp
    _ ≤ ∑ z ∈ insert p T, (d : ℝ) * (↑(w z) : ℝ)⁻¹ := Finset.sum_le_sum hw'
    _ = (d : ℝ) * ∑ z ∈ insert p T, (↑(w z) : ℝ)⁻¹ := (Finset.mul_sum _ _ _).symm
    _ ≤ (d : ℝ) * 8 := mul_le_mul_of_nonneg_left
      ((Finset.sum_le_sum_of_subset_of_nonneg hsub
        fun z _ _ => inv_nonneg.mpr (Nat.cast_nonneg (w z))).trans hs)
      (Nat.cast_nonneg d)
    _ = 8 * (d : ℝ) := mul_comm _ _
  have hn : (insert p T).card ≤ 8 * d := by exact_mod_cast hcard
  rw [Finset.card_insert_of_not_mem hp] at hn
  omega

theorem choose_meet (C T U : Finset X) (f g : X → X)
    (hT : T.card < 8 * C.card) (hU : U.card < 8 * C.card) :
    ∃ t ∈ C, (fiber T f t).card < 16 ∧ (fiber U g t).card < 16 := by
  let A := saturated C T f
  let B := saturated C U g
  have hA : 16 * A.card ≤ T.card := saturated_card C T f
  have hB : 16 * B.card ≤ U.card := saturated_card C U g
  have hUnion := Finset.card_union_le A B
  have hlt : (A ∪ B).card < C.card := by omega
  have h : ¬ C ⊆ A ∪ B := fun hsub => (not_le_of_gt hlt) (Finset.card_le_card hsub)
  obtain ⟨t, ht, ht'⟩ := Finset.not_subset.mp h
  refine ⟨t, ht, lt_of_not_ge ?_, lt_of_not_ge ?_⟩
  · intro hn
    exact ht' (Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨ht, hn⟩)))
  · intro hn
    exact ht' (Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨ht, hn⟩)))

private def incident (S : Finset X) (P : Finset (X × X)) (e : X → X × X) :
    Finset X :=
  S.filter fun z => e z ∈ P

private theorem insert_incident_erase (S : Finset X) (P : Finset (X × X))
    (e : X → X × X) (he : Function.Injective e) (a : X) (ha : a ∈ S) (hp : e a ∈ P) :
    insert a (incident S (P.erase (e a)) e) = incident S P e := by
  ext z
  simp only [incident, Finset.mem_insert, Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro (rfl | ⟨hz, _, hez⟩)
    · exact ⟨ha, hp⟩
    · exact ⟨hz, hez⟩
  · rintro ⟨hz, hez⟩
    by_cases h : z = a
    · exact Or.inl h
    · right
      exact ⟨hz, fun h' => h (he h'), hez⟩

private theorem restore_cap (S : Finset X) (P : Finset (X × X)) (p : X × X)
    (t : X) (m : X × X → X) (e : X → X × X) (he : Function.Injective e)
    (hcap : ∀ u, (fiber (incident S (P.erase p) e) (fun z => m (e z)) u).card ≤ 16)
    (hnew : (∃ z ∈ S, e z = p) →
      (fiber (incident S (P.erase p) e) (fun z => m (e z)) t).card < 16) :
    ∀ u, (fiber (incident S P e) (fun z => if e z = p then t else m (e z)) u).card ≤
      16 := by
  intro u
  let Q := incident S (P.erase p) e
  let B := S.filter fun z => e z = p ∧ t = u
  have hsubset : fiber (incident S P e) (fun z => if e z = p then t else m (e z)) u ⊆
      fiber Q (fun z => m (e z)) u ∪ B := by
    intro z hz
    obtain ⟨hz, hm⟩ := Finset.mem_filter.mp hz
    obtain ⟨hS, hP⟩ := Finset.mem_filter.mp hz
    apply Finset.mem_union.mpr
    by_cases h : e z = p
    · exact Or.inr (Finset.mem_filter.mpr ⟨hS, h, by simpa [h] using hm⟩)
    · exact Or.inl (Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨hS, Finset.mem_erase.mpr ⟨h, hP⟩⟩, by
          simpa [h] using hm⟩)
  have hc := Finset.card_le_card hsubset
  by_cases hB : B.Nonempty
  · obtain ⟨z, hz⟩ := hB
    obtain ⟨hzS, hzp, htu⟩ := Finset.mem_filter.mp hz
    have hsmall : B ⊆ {z} := by
      intro a ha
      exact Finset.mem_singleton.mpr (he ((Finset.mem_filter.mp ha).2.1.trans hzp.symm))
    have hBcard : B.card ≤ 1 := by simpa using Finset.card_le_card hsmall
    have hstrict : (fiber Q (fun z => m (e z)) u).card < 16 := by
      rw [← htu]
      exact hnew ⟨z, hzS, hzp⟩
    have hu := Finset.card_union_le (fiber Q (fun z => m (e z)) u) B
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hB, Finset.union_empty] at hc
    exact hc.trans (hcap u)

/-- Assign a common image to each ordered pair with at most sixteen occurrences
of any image at either fixed endpoint. -/
theorem balanced_meet {X : Type} [Fintype X] [DecidableEq X] [Nonempty X]
    (R : X → Finset X) (S : Finset X) (h : Light R S) :
    ∃ m : X → X → X, Balanced R S m := by
  let d (p : X × X) := (R p.1 ∩ R p.2).card
  have assign : ∀ P : Finset (X × X), P ⊆ S ×ˢ S →
      ∃ m : X × X → X,
        (∀ p ∈ P, m p ∈ R p.1 ∩ R p.2) ∧
        (∀ x u, (fiber (incident S P (fun z => (x, z))) (fun z => m (x, z)) u).card ≤ 16) ∧
        (∀ y u, (fiber (incident S P (fun z => (z, y))) (fun z => m (z, y)) u).card ≤ 16) := by
    intro P
    induction P using Finset.strongInductionOn with
    | _ P ih =>
      intro hP
      by_cases hnonempty : P.Nonempty
      · -- Removing a largest intersection leaves only earlier edges.
        obtain ⟨⟨a, b⟩, hp, hmax⟩ := P.exists_max_image d hnonempty
        obtain ⟨ha, hb⟩ := Finset.mem_product.mp (hP hp)
        let Q := P.erase (a, b)
        let C := R a ∩ R b
        let T := incident S Q (fun z => (a, z))
        let U := incident S Q (fun z => (z, b))
        obtain ⟨m, hm, hrow, hcol⟩ := ih Q (Finset.erase_ssubset hp)
          ((Finset.erase_subset _ _).trans hP)
        have hleft : Function.Injective (fun z : X => (a, z)) :=
          fun _ _ h' => congrArg Prod.snd h'
        have hright : Function.Injective (fun z : X => (z, b)) :=
          fun _ _ h' => congrArg Prod.fst h'
        have hT : T.card < 8 * C.card := by
          have hrestore : insert b T = incident S P (fun z => (a, z)) :=
            insert_incident_erase S P _ hleft b hb hp
          refine earlier_card_lt S T b (fun z => d (a, z)) C.card ?_ ?_ ?_ (h.2 a ha)
          · rw [hrestore]
            exact Finset.filter_subset _ _
          · simp [T, Q, incident]
          · rw [hrestore]
            intro z hz
            obtain ⟨hzS, hzP⟩ := Finset.mem_filter.mp hz
            exact ⟨h.1 a ha z hzS, hmax (a, z) hzP⟩
        have hU : U.card < 8 * C.card := by
          have hrestore : insert a U = incident S P (fun z => (z, b)) :=
            insert_incident_erase S P _ hright a ha hp
          have hs : ∑ z ∈ S, (↑(d (z, b)) : ℝ)⁻¹ ≤ 8 := by
            simpa only [d, Finset.inter_comm (R b)] using h.2 b hb
          refine earlier_card_lt S U a (fun z => d (z, b)) C.card ?_ ?_ ?_ hs
          · rw [hrestore]
            exact Finset.filter_subset _ _
          · simp [U, Q, incident]
          · rw [hrestore]
            intro z hz
            obtain ⟨hzS, hzP⟩ := Finset.mem_filter.mp hz
            exact ⟨h.1 z hzS b hb, hmax (z, b) hzP⟩
        obtain ⟨t, ht, htT, htU⟩ :=
          choose_meet C T U (fun z => m (a, z)) (fun z => m (z, b)) hT hU
        refine ⟨fun p => if p = (a, b) then t else m p, ?_, ?_, ?_⟩
        · intro p hp'
          by_cases heq : p = (a, b)
          · subst p
            simpa only [if_pos rfl] using ht
          · simpa only [if_neg heq] using hm p (Finset.mem_erase.mpr ⟨heq, hp'⟩)
        · intro x
          refine restore_cap S P (a, b) t m (fun z => (x, z))
            (fun _ _ h' => congrArg Prod.snd h') (hrow x) ?_
          rintro ⟨z, _, heq⟩
          have hx := congrArg Prod.fst heq
          change x = a at hx
          subst x
          exact htT
        · intro y
          refine restore_cap S P (a, b) t m (fun z => (z, y))
            (fun _ _ h' => congrArg Prod.fst h') (hcol y) ?_
          rintro ⟨z, _, heq⟩
          have hy := congrArg Prod.snd heq
          change y = b at hy
          subst y
          exact htU
      · rw [Finset.not_nonempty_iff_eq_empty.mp hnonempty]
        obtain ⟨x₀⟩ := ‹Nonempty X›
        exact ⟨fun _ => x₀, by simp [incident, fiber]⟩
  obtain ⟨m, hm, hrow, hcol⟩ := assign (S ×ˢ S) (fun _ hp => hp)
  refine ⟨fun x y => m (x, y), ?_, ?_, ?_⟩
  · intro x hx y hy
    exact hm (x, y) (Finset.mem_product.mpr ⟨hx, hy⟩)
  · intro x hx u
    have hrowS : incident S (S ×ˢ S) (fun z => (x, z)) = S :=
      Finset.filter_true_of_mem fun z hz => Finset.mem_product.mpr ⟨hx, hz⟩
    simpa only [hrowS, fiber] using hrow x u
  · intro y hy u
    have hcolS : incident S (S ×ˢ S) (fun z => (z, y)) = S :=
      Finset.filter_true_of_mem fun z hz => Finset.mem_product.mpr ⟨hz, hy⟩
    simpa only [hcolS, fiber] using hcol y u

#print axioms fiber
#print axioms earlier_card_lt
#print axioms choose_meet
#print axioms balanced_meet

end Andreev.Word
