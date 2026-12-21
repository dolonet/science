import GridRows

namespace DG285.Plane
open Grid
open scoped BigOperators

local instance : Fintype Record :=
  Fintype.ofEquiv (Bool × Bool × Bool) {
    toFun := fun (l, r, v) => ⟨l, r, v⟩
    invFun := fun r => (r.left, r.right, r.result)
    left_inv := by
      rintro ⟨l, r, v⟩
      rfl
    right_inv := by
      intro r
      cases r
      rfl
  }

local instance (node : Node n j) (r : Record) : Decidable (Legal node r) := by
  cases node <;> unfold Legal <;> infer_instance

local instance (j i : Fin s) (x : Bool) (r : Record) (node : Node n j.val) :
    Decidable (Compare j i x r node) := by
  cases node <;> unfold Compare <;> infer_instance

variable {F K : Type} [Field F] [Fintype F] [Field K]
variable {s n : ℕ} (t : Tower F K) (z : Scheme F s) (c : Circuit n s)

local instance [DecidableEq F] (a b u v : F) : Decidable (PairTest z c a b u v) := by
  unfold PairTest
  infer_instance

/-- Decide the three D.1 conditions at the given base-field coordinates. -/
def checkPair [DecidableEq F] (a b u v : F) : Bool :=
  decide (PairTest z c a b u v)

theorem checkPair_correct [DecidableEq F] (a b u v : F) :
    checkPair z c a b u v = true ↔ PairTest z c a b u v :=
  decide_eq_true_iff _

/-- At the retained address `t.pt a b`, test the candidates `y = t.pair u v`. -/
def checkList [DecidableEq F] [DecidableEq K] (a b : F) (y : K) : Bool :=
  decide (∃ u v : F, y = t.pair u v ∧ PairTest z c a b u v)

theorem checkList_correct [DecidableEq F] [DecidableEq K] (a b : F) (y : K) :
    checkList t z c a b y = true ↔ y ∈ lists t z c (t.pt a b) := by
  change decide (∃ u v : F, y = t.pair u v ∧ PairTest z c a b u v) = true ↔ _
  rw [decide_eq_true_iff]
  constructor
  · rintro ⟨u, v, hy, htest⟩
    exact ⟨a, b, u, v, rfl, hy, htest⟩
  · rintro ⟨a', b', u, v, hpt, hy, htest⟩
    have hab : (a, b) = (a', b') := t.pt_inj hpt
    cases hab
    exact ⟨u, v, hy, htest⟩

private def checkListImage [DecidableEq F] [DecidableEq K] (f : K → K) (x y : K) :
    Bool :=
  decide (∃ a b u v : F, x = t.pt a b ∧ y = f (t.pair u v) ∧ PairTest z c a b u v)

private theorem checkListImage_correct [DecidableEq F] [DecidableEq K]
    (f : K → K) (x y : K) :
    checkListImage t z c f x y = true ↔ y ∈ f '' lists t z c x := by
  rw [checkListImage, decide_eq_true_iff, Set.mem_image]
  constructor
  · rintro ⟨a, b, u, v, hx, hy, htest⟩
    exact ⟨t.pair u v, ⟨a, b, u, v, hx, rfl, htest⟩, hy.symm⟩
  · rintro ⟨_, ⟨a, b, u, v, hx, rfl, htest⟩, hy⟩
    exact ⟨a, b, u, v, hx, hy.symm, htest⟩

/-- Check an arbitrary field address by searching for coordinate witnesses. -/
def checkListAt [DecidableEq F] [DecidableEq K] (x y : K) : Bool :=
  checkListImage t z c id x y

theorem checkListAt_correct [DecidableEq F] [DecidableEq K] (x y : K) :
    checkListAt t z c x y = true ↔ y ∈ lists t z c x := by
  simpa only [checkListAt, Set.image_id] using checkListImage_correct t z c id x y

private theorem mem_rows_iff (x : K) : x ∈ rows t ↔ ∃ a b : F, x = t.pt a b := by
  constructor
  · intro hx
    obtain ⟨⟨a, b⟩, _, he⟩ := Finset.mem_map.mp hx
    exact ⟨a, b, he.symm⟩
  · rintro ⟨a, b, rfl⟩
    exact pt_mem t a b

/-- Use the same priority of branches as `Andreev.paddedRow`. -/
def checkPaddedRow [DecidableEq F] [DecidableEq K] (Z : Finset K) (x y : K) : Bool :=
  if ∃ a b : F, x = t.pt a b then
    let scale := ∏ w ∈ Z, (x - w)
    checkListImage t z c (fun v => scale * v) x y
  else if x ∈ Z then decide (y = 0)
  else true

theorem checkPaddedRow_correct [DecidableEq F] [DecidableEq K]
    (Z : Finset K) (x y : K) :
    checkPaddedRow t z c Z x y = true ↔ y ∈ Andreev.paddedRow (rows t) Z (lists t z c) x := by
  have hscale : (Andreev.rootProduct Z).eval x = ∏ w ∈ Z, (x - w) := by
    simp [Andreev.rootProduct, Polynomial.eval_prod]
  by_cases hx : ∃ a b : F, x = t.pt a b
  · simp only [checkPaddedRow, Andreev.paddedRow, if_pos hx,
      if_pos ((mem_rows_iff t x).mpr hx), hscale, checkListImage_correct]
  · by_cases hz : x ∈ Z <;> simp [checkPaddedRow, Andreev.paddedRow, mem_rows_iff t x, hx, hz]

#print axioms checkPair
#print axioms checkPair_correct
#print axioms checkList
#print axioms checkList_correct
#print axioms checkListAt
#print axioms checkListAt_correct
#print axioms checkPaddedRow
#print axioms checkPaddedRow_correct
#print axioms Tower.pt_inj

end DG285.Plane
