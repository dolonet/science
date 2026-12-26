import Grid.PhysicalIndices

/-! Generating the admissible placements with two independent tests,
one for each projection. No set of translated terms has to be stored. -/
namespace Grid.Physical
open Finset Succinct SuccinctCost Scan
open ScanDigits (SignedRow signedSum)
variable {d B : ℕ} {n : Fin d → ℤ}
variable {X : Finset (Point (Fin d))} {l : List (Raw (Fin d) B)}
variable {D : Tape X l} {k i j : ℕ}

def inField (F : Book D) (u : Ref X l) (s : Side) (x : Arg X 3) : Plan X B 10 :=
  .flip (scanField F u s (fun y => .flip (eqArg x y)))

def same (F : Book D) (u v : Ref X l) (s : Side) : Plan X B 12 :=
  .both (scanField F u s (inField F v s)) (scanField F v s (inField F u s))

def projectedFrom (F : Book D) (v : Ref X l) (s : Side) : Plan X B 16 :=
  .flip (raw F (fun i => .flip (same F v (some (.inl i)) s)))

def fits (F : Book D) (r : Reg X l) (z : Offset X) : Plan X B 17 :=
  let v : Ref X l := some (.inr (r.a,r.b,z))
  .both (projectedFrom F v .pos) (projectedFrom F v .neg)

variable {E : Tape (screen n) l}

theorem in_field (hn : ∀ i, 1 ≤ n i) (F : Book E) (u : Ref (screen n) l) (s : Side)
    (x : Arg (screen n) 3) :
    (inField F u s x).answer E = true ↔ denote E x.val ∈ side s (lookup (unpack u)) := by
  rw [inField,Plan.answer,bnot_true,
    field_plan F u s (fun y => .flip (eqArg x y)) (fun y => ¬denote E x.val = y)
      (fun a => (bnot_true _).trans (not_congr (eq_spec hn x a)))]
  simp

theorem same_hit (hn : ∀ i, 1 ≤ n i) (F : Book E) (u v : Ref (screen n) l) (s : Side) :
    (same F u v s).answer E = true ↔ sameField u v s = true := by
  rw [same,Plan.answer,Bool.and_eq_true,same_field,
    field_plan F u s _ (fun x => x ∈ side s (lookup (unpack v))) (in_field hn F v s),
    field_plan F v s _ (fun x => x ∈ side s (lookup (unpack u))) (in_field hn F u s)]
  exact ⟨fun h => Subset.antisymm (fun _ => h.1 _) (fun _ => h.2 _),
    fun h => ⟨fun _ => h ▸ id,fun _ => h ▸ id⟩⟩

theorem flip_answer (p : Plan X B i) : p.flip.answer D = true ↔ ¬p.answer D = true :=
  bnot_true _

theorem both_answer (p : Plan X B i) (q : Plan X B j) :
    (Plan.both p q).answer D = true ↔ p.answer D = true ∧ q.answer D = true :=
  by rw [Plan.answer,Bool.and_eq_true]

theorem projected_hit (hn : ∀ i, 1 ≤ n i) (F : Book E) (u : Ref (screen n) l) (s : Side) :
    (projectedFrom F u s).answer E = true ↔ found u s = true := by
  rw [projectedFrom,Plan.answer,bnot_true,raw_spec,found,existsAt,bnot_true,raw_hit]
  simp only [flip_answer,bnot_true,same_hit hn]

theorem fits_hit (hn : ∀ i, 1 ≤ n i) (F : Book E) (r : Reg (screen n) l)
    (z : Offset (screen n)) :
    (fits F r z).answer E = true ↔ permitted r z = true := by
  simp only [fits,both_answer,Bool.and_eq_true,projected_hit hn,permitted]

def allOffsets (D : Tape X l) (p : Offset X → Plan X B i) : Plan X B (i+2) :=
  .all D.listing.cells (fun x => .all D.listing.cells (fun y => p (D.cell x,D.cell y)))

theorem offsets_answer (D : Tape X l) (p : Offset X → Plan X B i) :
    (allOffsets D p).answer D = true ↔ ∀ z, (p z).answer D = true :=
  offsets_hit D (fun z => (p z).answer D)

def rowGrade (i : ℕ) := max 19 (i+1)+4

def rows (F : Book D) (r : Reg X l) (s : Source)
    (p : Ref X l → Plan X B i) : Plan X B (rowGrade i) :=
  match s with
  | .input => .lift (by unfold rowGrade; omega) (raw F (fun j => p (some (.inl j))))
  | .proposed => allOffsets D (fun z =>
      alt (.flip (fits F r z)) (p (some (.inr (r.a,r.b,z)))))

theorem rows_answer (hn : ∀ i, 1 ≤ n i) (F : Book E) (r : Reg (screen n) l)
    (s : Source) (p : Ref (screen n) l → Plan (screen n) B i) :
    (rows F r s p).answer E = true ↔ rowsAll E r s (fun a => (p a).answer E) = true := by
  cases s with
  | input => rw [rows,Plan.answer,raw_spec,rowsAll,raw_hit]
  | proposed =>
    rw [rows,offsets_answer,rowsAll,offsets_hit]
    simp only [alt_hit,flip_answer,bnot_true,fits_hit hn,Bool.or_eq_true]

end Grid.Physical
