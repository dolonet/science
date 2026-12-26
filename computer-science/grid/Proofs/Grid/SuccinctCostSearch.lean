import Grid.SuccinctCostSets

/-!
# Polynomial complement verification for R, S and I

The patch condition is tested by a second fitting operation. The candidate
mask already lies inside the screen, so a cell in its closure lies there
too. Thus both fitting tests can scan pairs of listed cells.
-/

namespace Grid.SuccinctCost
open Finset Succinct Recognition
open Isolation (Term)
open Complexity (Mode)
variable {G : Type} [AddCommGroup G] [DecidableEq G]
variable {X A Y U : Finset G} {D : Finset (Term G)}

def fullTest (X : Finset G) (D : Finset (Term G)) (A Y : Finset G) :=
  ∀ z ∈ displacements X, shift (A ∪ Y) z ⊆ X → occurs D A Y z

def closedTest (X U : Finset G) :=
  ∀ x ∈ X, (∀ z ∈ displacements X, shift U z ⊆ X → x+z ∈ X) → x ∈ U

def guard (X : Finset G) (D : Finset (Term G)) (A Y : Finset G) : Mode → Prop
  | .R => True
  | .S => fullTest X D A Y
  | .I => fullTest X D A Y ∧ closedTest X (A ∪ Y)

theorem fullTest_iff (hc : Clean X D) (hs : A ∪ Y ⊆ X) (hn : (A ∪ Y).Nonempty) :
    fullTest X D A Y ↔ starts X D A Y = fits X (A ∪ Y) := by
  constructor
  · intro h
    refine Subset.antisymm (fun _ hz => (fits_iff hn).mpr (starts_fit hc hz)) ?_
    intro z hz
    have hd := fit_disp hs hn hz
    exact mem_starts.mpr ⟨hd,h z hd ((fits_iff hn).mp hz)⟩
  · intro h z _ hm
    exact (mem_starts.mp (h.symm ▸ (fits_iff hn).mpr hm : z ∈ starts X D A Y)).2

theorem closedTest_iff (hs : U ⊆ X) (hu : U.Nonempty) :
    closedTest X U ↔ fits X (fits X U) = U := by
  have zero : (0:G) ∈ fits X U := (fits_iff hu).mpr (by rwa [shift_zero])
  have hf : (fits X U).Nonempty := ⟨_,zero⟩
  constructor
  · intro h
    refine Subset.antisymm ?_ ((dual_subset hf hu).mp Subset.rfl)
    intro x hx
    have hh := (fits_iff hf).mp hx
    exact h x (by simpa using hh (shifted zero x))
      (fun z _ hz => by simpa [add_comm] using hh (shifted ((fits_iff hu).mpr hz) x))
  · intro he x _ h
    rw [← he]
    apply (fits_iff hf).mpr
    intro w hw
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hw
    simpa [add_comm] using h z (fit_disp hs hu hz) ((fits_iff hu).mp hz)

theorem guard_iff (hc : Clean X D) (hs : A ∪ Y ⊆ X) (hn : (A ∪ Y).Nonempty) (m : Mode) :
    guard X D A Y m ↔ modeOK X m (A ∪ Y) (starts X D A Y) := by
  cases m with
  | R => rfl
  | S => exact fullTest_iff hc hs hn
  | I => exact and_congr (fullTest_iff hc hs hn) (closedTest_iff hs hn)

namespace Test
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {B : ℕ}
variable {X A Y E : Finset (Point ι)} {D : Finset (Term (Point ι))}

def fitsBoth (c : Data B X D) (ha : A.card ≤ B) (hy : Y.card ≤ B) (z : Point ι) :
    Test B 10 (shift (A ∪ Y) z ⊆ X) :=
  ((contains c.dim ha c.cells z).both (contains c.dim hy c.cells z)).same
    (by rw [shift_union,union_subset_iff])

def full (c : Data B X D) (ha : A.card ≤ B) (hy : Y.card ≤ B) :
    Test B 20 (fullTest X D A Y) :=
  forDisplacements c.cells (P:=fun z => shift (A ∪ Y) z ⊆ X → occurs D A Y z)
    (fun z => (fitsBoth c ha hy z).imp (atPosition c ha hy z))

def closure (c : Data B X D) (ha : A.card ≤ B) (hy : Y.card ≤ B) :
    Test B 20 (closedTest X (A ∪ Y)) := by
  refine every X c.cells (P:=fun x =>
    (∀ z ∈ displacements X, shift (A ∪ Y) z ⊆ X → x+z ∈ X) → x ∈ A ∪ Y) ?_
  intro x _
  have clause := forDisplacements c.cells
    (P:=fun z => shift (A ∪ Y) z ⊆ X → x+z ∈ X)
    (fun z => (fitsBoth c ha hy z).imp (member c.dim c.cells x z))
  have inSet : Test B 8 (x ∈ A ∪ Y) :=
    ((member c.dim ha x 0).either (member c.dim hy x 0)).same (by simp)
  exact clause.imp inSet

def restrictions (c : Data B X D) (ha : A.card ≤ B) (hy : Y.card ≤ B)
    (m : Mode) : Test B 21 (guard X D A Y m) := by
  cases m with
  | R => exact (yes B).up (by decide)
  | S => exact (full c ha hy).up (by decide)
  | I => exact (full c ha hy).both (closure c ha hy)

def candidate (c : Data B X D) (a b : ↥D) (m : Mode) :
    Test B 23 (admissible X m D a.val.pos b.val.neg) := by
  have hp := c.pos a.property
  have hn := c.neg b.property
  refine (((nonempty hp).either (nonempty hn)).both ((apart c.dim hp hn).both
    (restrictions c hp hn m))).same ?_
  apply and_congr_right
  intro ne
  exact and_congr_right fun _ => guard_iff c.clean
    (union_subset (c.clean _ a.property).1 (c.clean _ b.property).2.1) (union_ne.mpr ne) m

def proposed (c : Data B X D) (ha : A.card ≤ B) (hy : Y.card ≤ B) (he : E.card ≤ B) :
    Test B 24 (Search A Y (starts X D A Y) E) := by
  refine (someDisplacement c.cells (P:=fun z => occurs D A Y z ∧ Matches A Y z E)
    (fun z => (atPosition c ha hy z).both (placement c.dim ha hy he z))).same ?_
  simp only [Search,mem_starts,and_assoc]

def searchVerifier (c : Data B X D) (m : Mode) (C : Packet X D) :
    Test B 33 (rejects X m D C) := by
  unfold rejects
  refine all (α:=↥D) (d:=31) (by simpa using c.terms) ?_
  intro a
  refine all (α:=↥D) (d:=29) (by simpa using c.terms) ?_
  intro b
  have he := (card_le_card (mem_powerset.mp (C a b).property)).trans c.cells
  exact ((candidate c a b m).both ((allows c he).agrees
    (proposed c (c.pos a.property) (c.neg b.property) he))).flip

end
end Test

variable {ι : Type} [Fintype ι] [DecidableEq ι] {B : ℕ}
variable {n : ι → ℤ} {D : Finset (Term (Point ι))}

theorem search_coNP (c : Data B (screen n) D) (m : Mode) :
    models (screen n) D ∉ family n m ↔
      ∃ C : Packet (screen n) D, (Test.searchVerifier c m C).value = true ∧
        (Test.searchVerifier c m C).steps ≤ (B+4)^33 := by
  rw [certificate c.clean]
  exact ⟨fun ⟨C,h⟩ => ⟨C,(Test.searchVerifier c m C).correct.mpr h,
    (Test.searchVerifier c m C).bound⟩,fun ⟨C,h,_⟩ => ⟨C,(Test.searchVerifier c m C).correct.mp h⟩⟩

end Grid.SuccinctCost

