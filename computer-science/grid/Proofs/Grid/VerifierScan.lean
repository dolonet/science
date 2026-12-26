import Grid.VerifierRule
import Grid.VerifierBudget

/-! The table test ranges over every image, rule, displacement and cell.
A disjunction over no records evaluates to false. -/
namespace Grid.Verifier
open Finset Gate Certificate
variable {G : Type} [AddCommGroup G] [DecidableEq G] {X : Finset G} {r k : ℕ}

section
variable {I : Type} (j : Field X → I)

noncomputable def accepts (E : Finset G) :=
  someBit fun p : Pair X =>
    both (enabled j p) (every fun i : ↥X =>
      let colour := lit (I:=I) (decide (i.val + delta p ∈ E))
      both (imp (bit (j (.inl i))) colour)
        (nand (bit (j (.inr (.inl i)))) colour))

theorem accepts_spec (x : I → Bool) {E : Finset G} (he : E ⊆ X) :
    eval x (accepts j E) = true ↔ E ∈ decode X (readCode (x ∘ j)) := by
  let w := x ∘ j
  have hh (p : Pair X) :
      (∀ i : ↥X, (x (j (.inl i)) = true → i.val + delta p ∈ E) ∧
        ¬(x (j (.inr (.inl i))) = true ∧ i.val + delta p ∈ E)) ↔
      Matches (readCode w).1 (readCode w).2.1 (delta p) E := by
    obtain ⟨hb,hw⟩ := union_subset_iff.mp (fields_sub w).1
    rw [Matches,← sub_at hb,← disjoint_at hw,forall_and]
    simp only [← black_bit,← white_bit]
    rfl
  simp only [accepts,enabled,eval_some,eval_every,eval_both,eval_imp,eval_nand,eval_bit,
    eval_lit,decide_eq_true_eq,hh,decode,mem_table,and_iff_right he,Search]
  constructor
  · rintro ⟨p,hp,hm⟩
    exact ⟨_,(mem_shifts w _).mpr ⟨p,hp,rfl⟩,hm⟩
  · rintro ⟨v,hv,hm⟩
    obtain ⟨p,hp,rfl⟩ := (mem_shifts w v).mp hv
    exact ⟨p,hp,hm⟩
end

abbrev Payload (X : Finset G) (r : ℕ) := Fin r → Record X
abbrev Address (X : Finset G) := ↥(X.powerset)
abbrev Port (X : Finset G) (r k : ℕ) := Fin k ⊕ Fin r × Field X ⊕ Address X

def input (b : Fin k → Bool) (w : Payload X r) (f : Address X → Bool) :
    Port X r k → Bool
  | .inl a => b a
  | .inr (.inl (i,j)) => w i j
  | .inr (.inr E) => f E

def recPort (X : Finset G) (k : ℕ) (i : Fin r) (j : Field X) : Port X r k :=
  .inr (.inl (i,j))

noncomputable def body (X : Finset G) (full : Bool) (r k : ℕ) :=
  both (budgetOK k (fun a => (Sum.inl a : Port X r k)) r)
    (both (every fun i : Fin r => legal (recPort X k i) full)
     (every fun E : Address X =>
       same (bit (.inr (.inr E))) (someBit fun i : Fin r => accepts (recPort X k i) E.val)))

def Correct (X : Finset G) (full : Bool) (b : Fin k → Bool) (w : Payload X r)
    (f : Address X → Bool) : Prop :=
  r ≤ Complexity.Projection.value b ∧
  (∀ i, Coherent (w i) ∧ Check X full (readCode (w i))) ∧
  (∀ E : Address X, f E = true ↔ ∃ i, E.val ∈ decode X (readCode (w i)))

theorem entry_spec {I : Type} (j : Field X → I) (x : I → Bool) (E : Address X) :
    eval x (accepts j E.val) = true ↔ E.val ∈ decode X (readCode (x ∘ j)) :=
  accepts_spec _ _ (mem_powerset.mp E.property)

theorem body_spec (full : Bool) (b : Fin k → Bool) (w : Payload X r) (f : Address X → Bool) :
    eval (input b w f) (body X full r k) = true ↔ Correct X full b w f := by
  simp only [body,eval_both,budget_spec,eval_every,legal_spec,eval_same,eval_bit,eval_some,
    entry_spec]
  rfl

/-- Each allocated record is checked, even if an earlier record denotes
the same search. Counting records before elimination of duplicates prevents
a verifier from accepting an over-budget description. -/
theorem to_dictionary (full : Bool) (b : Fin k → Bool) (w : Payload X r)
    (f : Address X → Bool) (h : Correct X full b w f) :
    Certificate.Dictionary X full ((univ.filter (fun E : Address X => f E = true)).image Subtype.val)
      (Complexity.Projection.value b) := by
  let D := univ.image (fun i => decode X (readCode (w i)))
  refine ⟨D,card_image_le.trans (by simpa using h.1),?_,?_⟩
  · intro d hd
    obtain ⟨i,_,rfl⟩ := mem_image.mp hd
    exact decode_allowed (h.2.1 i).2
  · ext E
    simp only [D,mem_biUnion,mem_image,mem_filter,mem_univ,true_and,id_eq]
    constructor
    · rintro ⟨_,⟨i,rfl⟩,he⟩
      have hs : E ⊆ X := (mem_table.mp he).1
      let F : Address X := ⟨E,mem_powerset.mpr hs⟩
      exact ⟨F,(h.2.2 F).mpr ⟨i,he⟩,rfl⟩
    · rintro ⟨F,hF,rfl⟩
      obtain ⟨i,hi⟩ := (h.2.2 F).mp hF
      exact ⟨_,⟨i,rfl⟩,hi⟩

theorem of_dictionary (o : Anchor G) (hx : X.Nonempty) (full : Bool) (b : Fin k → Bool)
    (f : Address X → Bool)
    (h : Certificate.Dictionary X full ((univ.filter (fun E : Address X => f E = true)).image Subtype.val)
      (Complexity.Projection.value b)) :
    ∃ r ≤ 2^X.card, ∃ w : Payload X r, Correct X full b w f := by
  have hs : (univ.filter (fun E : Address X => f E = true)).image Subtype.val ⊆ X.powerset := by
    intro E hE
    obtain ⟨F,_,rfl⟩ := mem_image.mp hE
    exact F.property
  obtain ⟨C,hc,hh,hcov⟩ := (certificate o hx hs).mp h
  let e := (Fintype.equivFin (↥C)).symm
  have hr : Fintype.card (↥C) ≤ min (Complexity.Projection.value b) (2^X.card) := by
    simpa using hc
  refine ⟨_,hr.trans (min_le_right ..),fun i => writeCode X (e i).val,
    hr.trans (min_le_left ..),?_,?_⟩
  · intro i
    have hg := hh _ (e i).property
    exact ⟨write_coherent hg,by rw [read_write hg]; exact hg⟩
  · intro E
    have he : f E = true ↔ E.val ∈ C.biUnion (decode X) := by
      rw [hcov,mem_image]
      constructor
      · intro hE
        exact ⟨E,mem_filter.mpr ⟨mem_univ _,hE⟩,rfl⟩
      · rintro ⟨F,hF,hv⟩
        rw [← (show F = E from Subtype.ext hv)]
        exact (mem_filter.mp hF).2
    rw [he,mem_biUnion]
    constructor
    · rintro ⟨c,hc',hd⟩
      obtain ⟨i,hi⟩ := e.surjective ⟨c,hc'⟩
      exact ⟨i,by dsimp only; rw [hi,read_write (hh c hc')]; exact hd⟩
    · rintro ⟨i,hi⟩
      rw [read_write (hh _ (e i).property)] at hi
      exact ⟨_,(e i).property,hi⟩

end Grid.Verifier
