import Grid.ScanStep

/-! A comparison is resolved by a path transcript, a propagation pass,
or one arbitrary bit per input cell. A plain scan has no such leaves. -/
namespace Grid.Scan
open Finset Succinct SuccinctCost
open Isolation (Term)
variable {ι : Type} [Fintype ι] [DecidableEq ι] {B : ℕ}
variable {X : Finset (Point ι)} {l : List (Raw ι B)}

def assigned (d : Tape X l) (r : Reg X l) (f : Family) (v : ↥X → Bool) (x : Point ι) :=
  inside d r f x && existsAt (cellsAll d) (fun y => decide (x = y.val) && v y)

theorem assigned_spec (d : Tape X l) (r : Reg X l) (f : Family) (v : ↥X → Bool)
    (x : Point ι) :
    assigned d r f v x = true ↔ x ∈ assignment r.frame f v := by
  rw [assigned,Bool.and_eq_true,inside_spec,existsAt,bnot_true,cells_hit,assignment,mem_filter]
  simp only [bnot_true,Bool.and_eq_true,decide_eq_true_eq]
  push_neg
  refine and_congr Iff.rfl ⟨?_,?_⟩
  · rintro ⟨y,rfl,hy⟩
    exact ⟨y.property,hy⟩
  · rintro ⟨h,hv⟩
    exact ⟨⟨x,h⟩,rfl,hv⟩

def misses (w : Point ι → Bool) (c : LocalClause ι) :=
  !(c.pos w && c.neg (fun x => !w x))

theorem misses_spec (w : Point ι → Bool) (E : Finset (Point ι))
    (h : ∀ x, w x = true ↔ x ∈ E) (c : LocalClause ι) (t : Term (Point ι))
    (hr : Reads c t) : misses w c = true ↔ ¬t.holds E := by
  rw [misses,bnot_true,Bool.and_eq_true,hr.1,hr.2]
  simp only [bnot_true,h,Term.holds,Finset.subset_iff,disjoint_left]

def counterCheck (d : Tape X l) (r : Reg X l) (f : Family) (v : ↥X → Bool) :=
  clausesAll d r f (misses (assigned d r f v))

theorem counter_spec (d : Tape X l) (r : Reg X l) (f : Family) :
    (∃ v, counterCheck d r f v = true) ↔ disagree r.frame f :=
  exists_congr fun v => clauses_hit d r f _ _
    (misses_spec _ _ (assigned_spec d r f v))

abbrev Transcript (X : Finset (Point ι)) :=
  {cs : List (WalkChoice X) // cs.length ≤ 4*X.card+3}

def Ticket (X : Finset (Point ι)) : Engine → Type
  | .plain | .horn _ => Unit
  | .path => Transcript X
  | .counterexample => ↥X → Bool

def compareAt (d : Tape X l) (r : Reg X l) (f : Family) : (b : Engine) → Ticket X b → Bool
  | .plain, _ => false
  | .horn k, _ => !SignedHorn.decideSat k (domain r.frame f) (constraints r.frame f)
  | .path, cs => pathCheck d r f cs.val
  | .counterexample, v => counterCheck d r f v

theorem compare_hit (d : Tape X l) (r : Reg X l) (f : Family) (b : Engine) :
    (∃ u, compareAt d r f b u = true) ↔ checker r.frame f b := by
  cases b with
  | plain => simp [compareAt,checker]
  | horn k => simp [compareAt,checker,Ticket]
  | path =>
    simp only [compareAt,Ticket,Transcript,Subtype.exists,exists_prop]
    exact path_check d r f
  | counterexample => exact counter_spec d r f

end Grid.Scan
