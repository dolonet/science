import Grid.BoundedPaths
import Grid.SignedHornTests
import Grid.SuccinctCostSearch
import Grid.WhiteProbability

/-! All tests for membership use a common pair of term indices.
The candidate comes from two projections of input terms. A proposed pair
can be discarded before any implication test when it exceeds the width. -/
namespace Grid.Signed
open Finset Succinct SuccinctCost Recognition SignedHorn Implication
open Isolation (Term)
open Complexity (Mode)

inductive Case
  | two
  | horn (kind : Kind)
  | general

variable {G : Type} [DecidableEq G] {D D' : Finset (Term G)} {X : Finset G}

def Case.width (k : Case) (D : Finset (Term G)) : Prop :=
  match k with
  | .two => AtMost D 2
  | .horn b => Narrow b D
  | .general => True

def Case.refute (k : Case) (X : Finset G) (C : Finset (Term G)) : Prop :=
  match k with
  | .two => emptyClause X C ∨ ∃ u : Lit G, u.1 ∈ X ∧
      Walk (edge X C) u (2*X.card) (flip u) ∧ Walk (edge X C) (flip u) (2*X.card) u
  | .horn b => decideSat b X C = false
  | .general => ∀ E ∈ X.powerset, ∃ t ∈ C, t.holds E

theorem refute_iff {k : Case} (hw : k.width D) (t : Term G) :
    k.refute X (force t ∪ D) ↔ ¬SatCNF X (force t ∪ D) := by
  cases k with
  | two => exact (unsat_walks (test_width _ hw)).symm
  | horn b => exact decideSat_false (force_narrow _ hw)
  | general => simp [Case.refute,SatCNF]

variable [AddCommGroup G]

def agree (k : Case) (X : Finset G) (D D' : Finset (Term G)) :=
  (∀ t ∈ D, k.refute X (force t ∪ D')) ∧ (∀ t ∈ D', k.refute X (force t ∪ D))

theorem agree_iff {k : Case} (h : k.width D) (h' : k.width D') :
    agree k X D D' ↔ models X D = models X D' := by
  rw [← Succinct.compare_iff,Compare,agree]
  simp only [refute_iff h,refute_iff h']

def tryPair (k : Case) (m : Mode) (X : Finset G) (D : Finset (Term G))
    (A B : Finset G) :=
  let T := starts X D A B
  admissible X m D A B ∧ k.width (terms A B T) ∧ agree k X D (terms A B T)

theorem check_pair {k : Case} {m : Mode} (h : k.width D) (hc : Clean X D)
    {a b : Term G} (ha : a ∈ D) (hb : b ∈ D) :
    tryPair k m X D a.pos b.neg ↔ admissible X m D a.pos b.neg ∧
      models X D = table X a.pos b.neg (starts X D a.pos b.neg) := by
  unfold tryPair
  dsimp only
  apply and_congr_right
  intro had
  have hv := candidate_valid hc ha hb had
  constructor
  · rintro ⟨hw,he⟩
    exact ((agree_iff h hw).mp he).trans (terms_eq ..)
  · intro he
    have hw : k.width (terms a.pos b.neg (starts X D a.pos b.neg)) := by
      cases k with
      | two => exact terms_narrow hc hv _ h he
      | horn b => exact terms_narrow_signed hc hv he h
      | general => trivial
    exact ⟨hw,(agree_iff h hw).mpr (he.trans (terms_eq ..).symm)⟩


def searchCheck (k : Case) (m : Mode) (X : Finset G) (D : Finset (Term G)) :=
  ∃ a ∈ D, ∃ b ∈ D, tryPair k m X D a.pos b.neg

def closedCheck (k : Case) (X : Finset G) (D : Finset (Term G)) :=
  ∀ z ∈ displacements X, ∀ t ∈ D,
    k.refute (X ∩ shift X (-z)) (force t ∪ moved D z)

theorem width_moved {k : Case} (hw : k.width D) (z : G) : k.width (moved D z) := by
  cases k with
  | two => exact moved_width hw z
  | horn b => exact moved_narrow hw z
  | general => trivial

theorem closed_check {k : Case} (hw : k.width D) :
    closedCheck k X D ↔ White.Closed X (models X D) := by
  unfold closedCheck White.Closed
  rw [closed_tests]
  simp only [refute_iff (width_moved hw _)]

theorem dictionary_check {k : Case} (hw : k.width D) :
    (closedCheck k X D ∧ ∀ t ∈ D, t.pos.Nonempty) ↔ Grid.Dictionary X (models X D) := by
  rw [dictionary_invariant (fun _ he => (mem_models.mp he).1),closed_check hw,and_comm]
  apply and_congr_left
  intro _
  simp [mem_models,Term.holds,Finset.subset_empty,nonempty_iff_ne_empty]

theorem search_check {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℤ}
    {F : Finset (Term (ι → ℤ))} {k : Case} (hw : k.width F)
    (hc : Clean (screen n) F) (m : Mode) :
    searchCheck k m (screen n) F ↔ models (screen n) F ∈ family n m := by
  rw [candidates hc,searchCheck]
  simp only [Subtype.exists,exists_prop]
  exact exists_congr fun _ => and_congr_right fun ha =>
    exists_congr fun _ => and_congr_right fun hb => check_pair hw hc ha hb

end Grid.Signed
