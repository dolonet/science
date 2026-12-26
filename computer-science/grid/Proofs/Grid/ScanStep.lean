import Grid.ScanTally
import Grid.ScanWalkCorrect

/-! Generating the local tests of an implication path on demand. -/
namespace Grid.Scan
open Finset Succinct SuccinctCost
open Isolation (Term)
variable {ι : Type} [Fintype ι] [DecidableEq ι] {B : ℕ}
variable {X : Finset (Point ι)} {l : List (Raw ι B)}
open Implication

def limited (d : Tape X l) (r : Reg X l) (f : Family) (p : Lit (Point ι) → Bool)
    (c : LocalClause ι) :=
  c.pos (fun x => inside d r f x && p (x,true)) &&
  c.neg (fun x => !inside d r f x || p (x,false))

theorem limited_spec (d : Tape X l) (r : Reg X l) (f : Family)
    (p : Lit (Point ι) → Bool) (c : LocalClause ι) (t : Term (Point ι)) (hc : Reads c t) :
    limited d r f p c = true ↔ limitedTo (domain r.frame f) t (fun j => p j = true) := by
  rw [limited,Bool.and_eq_true,hc.1,hc.2]
  simp only [limitedTo,Bool.and_eq_true,Bool.or_eq_true,bnot_true,inside_spec,
    or_iff_not_imp_left,not_not]

def hasLimited (d : Tape X l) (r : Reg X l) (f : Family) (p : Lit (Point ι) → Bool) :=
  existsAt (clausesAll d r f) (limited d r f p)

theorem limited_hit (d : Tape X l) (r : Reg X l) (f : Family) (p : Lit (Point ι) → Bool) :
    hasLimited d r f p = true ↔
      someClause r.frame f (fun t => limitedTo (domain r.frame f) t (fun j => p j = true)) := by
  rw [hasLimited,existsAt,bnot_true,someClause]
  apply not_congr
  exact clauses_hit d r f _ _ (fun c t h => (bnot_true _).trans
    (not_congr (limited_spec d r f p c t h)))

def walkChecks (d : Tape X l) (r : Reg X l) (f : Family) : WalkChecks r.frame f where
  startOK u := inside d r f u.1.val
  start_correct _ := inside_spec ..
  edgeOK u v := inside d r f u.1.val && (inside d r f v.1.val &&
    hasLimited d r f (fun j => decide (j = readLit u ∨ j = readLit (other v))))
  edge_correct u v := by
    simp only [Bool.and_eq_true,inside_spec,limited_hit,stepOK,decide_eq_true_eq]
  emptyOK := hasLimited d r f (fun _ => false)
  empty_correct := by simp only [limited_hit,Bool.false_eq_true]
  fuel := ⟨2 * activeSize d r f,by
    rw [active_size]
    have := card_le_card (domain_sub r.frame f)
    omega⟩
  fuel_correct := by simp [active_size]

def pathCheck (d : Tape X l) (r : Reg X l) (f : Family) (cs : List (WalkChoice X)) :=
  let w := walkChecks d r f
  (w.run w.initial cs).accepted

theorem path_check (d : Tape X l) (r : Reg X l) (f : Family) :
    (∃ cs, cs.length ≤ 4*X.card+3 ∧ pathCheck d r f cs = true) ↔ guess r.frame f := by
  refine ⟨fun ⟨cs,_,hs⟩ => (walkChecks d r f).sound cs hs,fun h => ?_⟩
  obtain ⟨cs,hl,hs⟩ := (walkChecks d r f).accepts_bounded_iff.mpr h
  have := card_le_card (domain_sub r.frame f)
  exact ⟨cs,by omega,hs⟩

end Grid.Scan
