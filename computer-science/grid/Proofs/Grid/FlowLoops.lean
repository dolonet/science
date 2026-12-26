import Grid.FlowDraw

/-! Generating the scan loops. A contradictory row is skipped. A
non-fitting shift contributes the neutral bit of the surrounding fold.
Both decisions are deterministic. -/
namespace Grid.Physical
open Finset Succinct SuccinctCost Scan
open ScanDigits (SignedRow signedSum)
variable {d B : ℕ} {n : Fin d → ℤ}
variable {X : Finset (Point (Fin d))} {l : List (Raw (Fin d) B)}
variable {D : Tape X l} {k i j : ℕ}
variable {E : Tape (screen n) l}
variable {b : Engine}

def Flow.offsets (D : Tape X l) (f : Fold) (p : Offset X → Flow X l i) : Flow X l (i+2) :=
  .loop f D.listing.cells fun a =>
    .loop f D.listing.cells fun c => p (D.cell a,D.cell c)

theorem Flow.offsets_fixed (D : Tape X l) (f : Fold) (p : Offset X → Flow X l i)
    (u : Leaf X l) :
    (offsets D f p).fixed D u = vote f (offsetsAll D) (fun z => (p z).fixed D u) := by
  cases f <;> simp [offsets,fixed,vote,existsAt,offsetsAll,cellsAll]

def Flow.indices (F : Book D) (f : Fold) (p : RawIndex l → Flow X l i) : Flow X l (i+2) :=
  .loop f D.listing.terms (fun t =>
    if h : keep F t = true then
      .lift (Nat.le_succ _) (p ⟨t,(keep_eq F t) ▸ h⟩)
    else .lift (by omega) (.test (.bit (ReaderStep.every f))))

theorem Flow.indices_fixed (F : Book D) (f : Fold) (p : RawIndex l → Flow X l i)
    (u : Leaf X l) :
    (indices F f p).fixed D u = vote f (rawAll l) (fun t => (p t).fixed D u) := by
  cases f <;> simp only [indices,fixed,vote,existsAt,rawAll]
  · congr 1
    funext j
    by_cases h : keep F j = true
    · simp [h,← keep_eq F,fixed]
    · simp [h,← keep_eq F,fixed,bit_answer,ReaderStep.every]
  · congr 2
    funext j
    by_cases h : keep F j = true
    · simp [h,← keep_eq F,fixed]
    · simp [h,← keep_eq F,fixed,bit_answer,ReaderStep.every]

def Flow.selectIf (f : Fold) (a : Plan X B 17) (p : Flow X l i) :
    Flow X l (max 18 i+1) :=
  match f with
  | .all => .branch false (.test (.flip a)) p
  | .any => .branch true (.test (.lift (Nat.le_succ _) a)) p

def Flow.items (F : Book D) (r : Reg X l) (f : Fold) (s : Source)
    (p : Ref X l → Flow X l i) : Flow X l (max 18 i+3) :=
  match s with
  | .input => .lift (by omega) (indices F f (fun t => p (some (.inl t))))
  | .proposed => offsets D f (fun z =>
      selectIf f (fits F r z) (p (some (.inr (r.a,r.b,z)))))

theorem Flow.items_fixed (hn : ∀ i, 1 ≤ n i) (F : Book E) (r : Reg (screen n) l)
    (f : Fold) (s : Source) (p : Ref (screen n) l → Flow (screen n) l i)
    (u : Leaf (screen n) l) :
    (items F r f s p).fixed E u = vote f (rowsAll E r s) (fun t => (p t).fixed E u) := by
  cases s with
  | input =>
    rw [items,fixed,indices_fixed]
    cases f <;> rfl
  | proposed =>
    rw [items,offsets_fixed]
    have he (z) := Bool.eq_iff_iff.mpr (fits_hit hn F r z)
    have flipBit (a : Plan (screen n) B 17) : a.flip.answer E = !(a.answer E) := rfl
    have castBit (a : Plan (screen n) B 17) :
        (Plan.lift (Nat.le_succ _) a).answer E = a.answer E := rfl
    cases f <;> simp [vote,existsAt,rowsAll,selectIf,fixed,combine,flipBit,castBit,he]

end Grid.Physical
