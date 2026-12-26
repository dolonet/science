import Grid.SuccinctCostSets

/-!
# Whole-figure dictionaries. One mask and two cells suffice

The first alternative checks the empty image. The other alternative
witnesses a translation failure. Every queried translated bit is read
at its inverse displacement, so constructing a new image is unnecessary.
-/

namespace Grid.SuccinctCost
open Finset Succinct
open Isolation (Term)
variable {G : Type} [AddCommGroup G] [DecidableEq G]
variable {X E : Finset G} {D : Finset (Term G)}

abbrev Move (X : Finset G) := ↥X.powerset × ↥X × ↥X

def moveBits (C : Move X) : (↥X → Bool) × (↥X → Bool) × (↥X → Bool) :=
  (fun i => decide (i.val ∈ C.1.val),fun i => decide (i=C.2.1),fun i => decide (i=C.2.2))

theorem move_injective : Function.Injective (moveBits (X:=X)) := by
  rintro ⟨E,x,y⟩ ⟨F,u,v⟩ h
  simp only [moveBits,Prod.mk.injEq] at h
  obtain ⟨a,b,c⟩ := h
  have e : E = F := by
    apply Subtype.ext
    ext z
    by_cases hz : z ∈ X
    · simpa using congrFun a ⟨z,hz⟩
    exact iff_of_false (fun he => hz (mem_powerset.mp E.property he))
      (fun hf => hz (mem_powerset.mp F.property hf))
  exact Prod.ext e (Prod.ext (by simpa using (congrFun b x).symm)
    (by simpa using (congrFun c y).symm))

def moveReject (D : Finset (Term G)) (C : Move X) :=
  accepts D ∅ ∨
    (shift C.1.val (C.2.1.val-C.2.2.val) ⊆ X ∧ accepts D C.1.val ∧
      ¬ accepts D (shift C.1.val (C.2.1.val-C.2.2.val)))

theorem models_iff (hs : E ⊆ X) : E ∈ models X D ↔ accepts D E :=
  mem_models.trans (and_iff_right hs)

theorem dictionary_certificate (hx : X.Nonempty) (D : Finset (Term G)) :
    ¬Dictionary X (models X D) ↔ ∃ C : Move X, moveReject D C := by
  rw [dictionary_invariant (fun _ he => (mem_models.mp he).1)]
  constructor
  · intro hn
    by_cases he : ∅ ∈ models X D
    · obtain ⟨x,hx⟩ := hx
      exact ⟨(⟨∅,by simp⟩,⟨x,hx⟩,⟨x,hx⟩),Or.inl (mem_models.mp he).2⟩
    by_contra miss
    apply hn
    refine ⟨he,?_⟩
    intro E ha z hs
    have ne : E.Nonempty := nonempty_iff_ne_empty.mpr fun h => he (h ▸ ha)
    obtain ⟨y,hy⟩ := ne
    obtain ⟨sub,yes⟩ := mem_models.mp ha
    by_contra bad
    let C : Move X := (⟨E,mem_powerset.mpr sub⟩,⟨y+z,hs (shifted hy z)⟩,⟨y,sub hy⟩)
    apply miss
    refine ⟨C,Or.inr ?_⟩
    dsimp only [C]
    rw [add_sub_cancel_left]
    exact ⟨hs,yes,fun ht => bad ((models_iff hs).mpr ht)⟩
  · rintro ⟨C,h⟩ hgood
    rcases h with he|⟨hf,ha,hr⟩
    · exact hgood.1 ((models_iff (empty_subset _)).mpr he)
    · exact hr ((models_iff hf).mp (hgood.2 _
        ((models_iff (mem_powerset.mp C.1.property)).mpr ha) _ hf))

theorem moved_term (t : Term G) (E : Finset G) (x y : G) :
    Matches t.pos t.neg (y-x) E ↔ t.holds (shift E (x-y)) := by
  rw [Matches,Isolation.Term.holds,shift_subset_iff,neg_sub]
  apply and_congr_right
  intro _
  constructor
  · intro h
    apply disjoint_left.mpr
    intro u hu hv
    have h' := mem_shift.mp hv
    rw [sub_eq_add_neg,neg_sub] at h'
    exact disjoint_left.mp h (shifted hu _) h'
  · intro h
    apply disjoint_left.mpr
    intro u hu hv
    obtain ⟨v,hv',rfl⟩ := mem_image.mp hu
    exact disjoint_left.mp h hv' (mem_shift.mpr (by rw [sub_eq_add_neg,neg_sub];exact hv))

namespace Test
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {B : ℕ}
variable {X E : Finset (Point ι)} {D : Finset (Term (Point ι))}

def movedAllows (c : Data B X D) (he : E.card ≤ B) (x y : Point ι) :
    Test B 15 (accepts D (shift E (x-y))) :=
  someIn D c.terms (P:=fun t => t.holds (shift E (x-y))) (fun t ht =>
    (placement c.dim (c.pos ht) (c.neg ht) he (y-x)).same (moved_term t E x y))

def moveVerifier (c : Data B X D) (C : Move X) :
    Test B 19 (moveReject D C) := by
  have he := (card_le_card (mem_powerset.mp C.1.property)).trans c.cells
  exact (allows c (show (∅ : Finset (Point ι)).card ≤ B from Nat.zero_le _)).either
    ((contains c.dim he c.cells (C.2.1.val-C.2.2.val)).both
      ((allows c he).both (movedAllows c he C.2.1.val C.2.2.val).flip))

end
end Test

variable {ι : Type} [Fintype ι] [DecidableEq ι] {B : ℕ}
variable {X : Finset (Point ι)} {D : Finset (Term (Point ι))}

theorem dictionary_coNP (c : Data B X D) (hx : X.Nonempty) :
    ¬Dictionary X (models X D) ↔
      ∃ C : Move X, (Test.moveVerifier c C).value = true ∧
        (Test.moveVerifier c C).steps ≤ (B+4)^19 := by
  rw [dictionary_certificate hx D]
  exact ⟨fun ⟨C,h⟩ => ⟨C,(Test.moveVerifier c C).correct.mpr h,
    (Test.moveVerifier c C).bound⟩,fun ⟨C,h,_⟩ => ⟨C,(Test.moveVerifier c C).correct.mp h⟩⟩

end Grid.SuccinctCost

