import Grid.VerifierData

/-! Reject overlap, empty masks, empty shift lists, contradictory copies
of a displacement bit, shifts leaving the screen and incomplete full lists.
All geometric tests in the wiring are constants for the given screen. -/
namespace Grid.Verifier
open Finset Gate Certificate
variable {G : Type} [AddCommGroup G] [DecidableEq G] {X A B T : Finset G}
variable {I : Type}

theorem black_bit (w : Record X) (i : ↥X) :
    w (.inl i) = true ↔ i.val ∈ (readCode w).1 := (mem_paint (fun a => w (.inl a)) i).symm
theorem white_bit (w : Record X) (i : ↥X) :
    w (.inr (.inl i)) = true ↔ i.val ∈ (readCode w).2.1 := (mem_paint (fun a => w (.inr (.inl a))) i).symm

theorem sub_at (h : A ⊆ X) (v : G) (E : Finset G) :
    (∀ i : ↥X, i.val ∈ A → i.val + v ∈ E) ↔ shift A v ⊆ E := by
  constructor
  · intro hm u hu
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    exact hm ⟨i,h hi⟩ hi
  · exact fun hs _ hi => hs (shifted hi _)

theorem disjoint_at (h : A ⊆ X) (v : G) (E : Finset G) :
    (∀ i : ↥X, ¬ (i.val ∈ A ∧ i.val + v ∈ E)) ↔ Disjoint (shift A v) E := by
  rw [disjoint_left]
  constructor
  · intro hm u hu he
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    exact hm ⟨i,h hi⟩ ⟨hi,he⟩
  · exact fun hs _ h => hs (shifted h.1 _) h.2

theorem any_cell (h : A ⊆ X) : (∃ i : ↥X, i.val ∈ A) ↔ A.Nonempty :=
  ⟨fun ⟨_,hi⟩ => ⟨_,hi⟩, fun ⟨i,hi⟩ => ⟨⟨i,h hi⟩,hi⟩⟩

theorem active (w : Record X) :
    (∃ p : Pair X, w (.inr (.inr p)) = true) ↔ (shifts w).Nonempty := by
  constructor
  · rintro ⟨p,hp⟩
    exact ⟨_,(mem_shifts w _).mpr ⟨p,hp,rfl⟩⟩
  · rintro ⟨v,hv⟩
    obtain ⟨p,hp,_⟩ := (mem_shifts w v).mp hv
    exact ⟨p,hp⟩

theorem shift_ok (hs : A ∪ B ⊆ X) (w : Record X) (full : Bool) (hc : Coherent w) :
    (Disjoint A B ∧ (A ∪ B).Nonempty ∧ (shifts w).Nonempty ∧
      ∀ p : Pair X, (w (.inr (.inr p)) = true → shift (A ∪ B) (delta p) ⊆ X) ∧
        (full = true → shift (A ∪ B) (delta p) ⊆ X → w (.inr (.inr p)) = true)) ↔
      Check X full (A,B,shifts w) := by
  constructor
  · rintro ⟨hd,hm,ha,hf⟩
    have hv : Valid X A B (shifts w) := by
      refine ⟨hd,hm,ha,?_⟩
      intro v ht
      obtain ⟨p,hp,rfl⟩ := (mem_shifts w v).mp ht
      exact (hf p).1 hp
    refine ⟨hs,(fields_sub w).2,Recognition.shifts_bound hv,hv,?_⟩
    intro ht
    apply (full_check hv hs).mpr
    intro i hi j hj h
    let p : Pair X := (⟨i,hi⟩,⟨j,hj⟩)
    exact (hc p).mp ((hf p).2 ht h)
  · rintro ⟨_,_,_,hv,hf⟩
    refine ⟨hv.sep,hv.mask,hv.active,fun p => ⟨fun h => hv.fits _ ((hc p).mp h),?_⟩⟩
    intro ht h
    apply (hc p).mpr
    rw [hf ht]
    exact (fits_iff hv.mask).mpr h

section
variable (j : Field X → I)

def mask (i : ↥X) := either (bit (j (.inl i))) (bit (j (.inr (.inl i))))
def enabled (p : Pair X) := bit (j (.inr (.inr p)))

noncomputable def consistent :=
  every (fun p : Pair X =>
    same (enabled j p)
      (someBit (fun q : Pair X => both (enabled j q) (lit (decide (delta q = delta p))))))

noncomputable def inside (p : Pair X) :=
  every (fun i : ↥X => imp (mask j i) (lit (decide (i.val + delta p ∈ X))))

noncomputable def legal (full : Bool) :=
  both (consistent j)
    (both (every (fun i : ↥X => nand (bit (j (.inl i))) (bit (j (.inr (.inl i))))))
    (both (someBit (mask j))
    (both (someBit (enabled j))
      (every fun p => both (imp (enabled j p) (inside j p))
        (imp (lit full) (imp (inside j p) (enabled j p)))))))

variable (x : I → Bool)

theorem consistent_spec : eval x (consistent j) = true ↔ Coherent (x ∘ j) := by
  simp only [consistent,enabled,eval_every,eval_same,eval_some,eval_both,eval_bit,
    eval_lit,decide_eq_true_eq,Coherent,mem_shifts,Function.comp_apply]

theorem mask_spec (i : ↥X) :
    eval x (mask j i) = true ↔ i.val ∈ (readCode (x ∘ j)).1 ∪ (readCode (x ∘ j)).2.1 := by
  rw [mask,eval_either,eval_bit,eval_bit,mem_union,← black_bit,← white_bit]
  rfl

theorem inside_spec (p : Pair X) :
    eval x (inside j p) = true ↔
      shift ((readCode (x ∘ j)).1 ∪ (readCode (x ∘ j)).2.1) (delta p) ⊆ X := by
  simp only [inside,eval_every,eval_imp,mask_spec,eval_lit,decide_eq_true_eq]
  exact sub_at (fields_sub _).1 _ _

theorem legal_spec (full : Bool) :
    eval x (legal j full) = true ↔ Coherent (x ∘ j) ∧ Check X full (readCode (x ∘ j)) := by
  let w := x ∘ j
  have hs := (fields_sub w).1
  have hb := (union_subset_iff.mp hs).1
  have hd : (∀ i : ↥X, ¬ (x (j (.inl i)) = true ∧ x (j (.inr (.inl i))) = true)) ↔
        Disjoint (readCode w).1 (readCode w).2.1 := by
    have := disjoint_at hb 0 (readCode w).2.1
    simp only [shift_zero,add_zero,← black_bit,← white_bit] at this
    exact this
  rw [legal,eval_both,consistent_spec]
  apply and_congr_right
  intro hc
  rw [eval_both,eval_both,eval_both]
  simp only [eval_every,eval_nand,eval_bit,eval_lit,eval_some,mask_spec,eval_both,eval_imp,
    inside_spec,enabled]
  rw [hd,any_cell hs,show (∃ p : Pair X, x (j (.inr (.inr p))) = true) ↔
    (shifts w).Nonempty from active w]
  exact shift_ok hs w full hc

end
end Grid.Verifier
