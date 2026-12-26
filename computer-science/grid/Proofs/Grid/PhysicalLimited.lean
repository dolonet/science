import Grid.PhysicalClauses

/-! Instantiating literal queries for implication paths. The two
positions in an implication edge are offered as a constant-size set. -/
namespace Grid.Physical
open Finset Succinct SuccinctCost Scan
open ScanDigits (SignedRow signedSum)
variable {d B : ℕ} {n : Fin d → ℤ}
variable {X : Finset (Point (Fin d))} {l : List (Raw (Fin d) B)}
variable {D : Tape X l} {k i j : ℕ}

open Implication
def active (F : Book D) (r : Reg X l) (f : Family) (x : Arg X 5) : Plan X B 15 :=
  match f with
  | .translated => probe F r x (.inter .window (.move .window false))
  | _ => .lift (by decide) (probe F r x .window)

def req (F : Book D) (r : Reg X l) (f : Family) (p : Query X B 12) : Query X B 19 :=
  fun s x =>
    if s then .lift (by decide) (.both (active F r f x) (p s x))
    else alt (.flip (active F r f x)) (p s x)

def can (F : Book D) (r : Reg X l) (f : Family) (p : Query X B 12) :
    Plan X B (clauseGrade 19+1) :=
  .flip (noClause F r f (req F r f p))

def refArg (D : Tape X l) (v : Cursor X) : Arg X 1 :=
  ⟨named D v.1,le_rfl⟩

def sameLit (D : Tape X l) (v : Cursor X) (s : Bool) (x : Arg X 5) : Plan X B 8 :=
  .both (eqArg x (refArg D v)) (.bit (decide (s = v.2)))

def pair (D : Tape X l) (u v : Cursor X) : Query X B 12 :=
  fun s x => .lift (by decide) (alt (sameLit D u s x) (sameLit D (other v) s x))

def emptyQuery : Query X B 12 := fun _ _ => .lift (by decide) (.bit false)

variable {E : Tape (screen n) l}

theorem lift_answer (h : i ≤ j) (p : Plan X B i) :
    (Plan.lift h p).answer D = p.answer D := rfl

theorem active_spec (hn : ∀ i, 1 ≤ n i) (F : Book E) (r : Reg (screen n) l) (f : Family)
    (x : Arg (screen n) 5) :
    (active F r f x).answer E = true ↔ denote E x.val ∈ domain r.frame f := by
  cases f <;> simp only [active,lift_answer,probe_spec hn,domain,Family.eval,Mask.eval,
    Bool.false_eq_true,if_false]

theorem can_spec (hn : ∀ i, 1 ≤ n i) (F : Book E) (r : Reg (screen n) l) (f : Family)
    (p : Query (screen n) B 12) (P : Lit (Point (Fin d)) → Prop) (h : Meaning E p P) :
    (can F r f p).answer E = true ↔
      someClause r.frame f (fun t => limitedTo (domain r.frame f) t P) := by
  let Y := domain r.frame f
  let Q : Lit (Point (Fin d)) → Prop :=
    fun u => if u.2 then u.1 ∈ Y ∧ P u else (u.1 ∈ Y → P u)
  have he : Meaning E (req F r f p) Q := by
    intro s x
    cases s <;> simp only [req,Q,Y,Bool.false_eq_true,if_false,if_true,lift_answer,
      both_answer,alt_hit,flip_answer,active_spec hn,or_iff_not_imp_left,not_not,h _ _]
  rw [can,flip_answer,no_clause hn F r f _ Q he]
  rfl

theorem pair_spec (hn : ∀ i, 1 ≤ n i) (E : Tape (screen n) l) (u v : Cursor (screen n)) :
    Meaning E (pair E u v) (fun j => j = readLit u ∨ j = readLit (other v)) := by
  intro s x
  simp only [pair,lift_answer,alt_hit,sameLit,both_answer,eq_spec hn,refArg,
    denote_named,bit_answer,decide_eq_true_eq,readLit,Prod.mk.injEq]

theorem empty_spec (D : Tape X l) : Meaning D emptyQuery (fun _ => False) := by
  intro _ _
  simp [emptyQuery,lift_answer,bit_answer]

end Grid.Physical
