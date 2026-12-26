import Grid.ScanPaths
import Grid.SignedHornWork

/-! Four executions of the same kind of finite program. Complement
verification reverses each loop and guesses a single image at a failed
comparison. There is no operation for negating a path guess. -/
namespace Grid.Scan
open Finset Succinct Signed
open Isolation (Term)
variable {G : Type} [AddCommGroup G] [DecidableEq G]
variable {X : Finset G} {D : Finset (Term G)}

inductive Engine
  | plain
  | path
  | horn (k : SignedHorn.Kind)
  | counterexample

def Engine.kind : Engine → Option Case
  | .plain => none
  | .path => some .two
  | .horn k => some (.horn k)
  | .counterexample => some .general

def Engine.reverse : Engine → Bool
  | .counterexample => true
  | _ => false

def Program.uses (b : Engine) : Program → Prop
  | .check _ _ => True
  | .both p q | .either p q => p.uses b ∧ q.uses b
  | .cells _ p | .shifts _ p | .chooseA p | .chooseB p
  | .rows _ _ p | .inner _ _ p => p.uses b
  | .compare k _ => b.kind = some k

def sense (b : Engine) (P : Prop) := if b.reverse then ¬P else P

def branch (b : Engine) (wantAll : Bool) (P Q : Prop) :=
  if b.reverse = wantAll then P ∨ Q else P ∧ Q

def select (b : Engine) : Fold → Fold
  | .all => if b.reverse then .any else .all
  | .any => if b.reverse then .all else .any

/-- A guessed assignment has exactly one bit per cell of the original
input. It is restricted to the active domain before examining clauses. -/
def assignment (r : Frame X D) (f : Family) (v : ↥X → Bool) :=
  (domain r f).filter (fun x => ∃ h : x ∈ X, v ⟨x,h⟩ = true)

def disagree (r : Frame X D) (f : Family) :=
  ∃ v : ↥X → Bool, eachClause r f (fun t => ¬t.holds (assignment r f v))

theorem assignment_onto (r : Frame X D) (f : Family) {E : Finset G} (h : E ⊆ domain r f) :
    ∃ v, assignment r f v = E := by
  refine ⟨fun x => decide (x.val ∈ E),?_⟩
  ext x
  simp only [assignment,mem_filter,decide_eq_true_eq]
  exact ⟨fun ⟨_,_,hx⟩ => hx,fun hx => ⟨h hx,domain_sub r f (h hx),hx⟩⟩

theorem disagree_iff (hc : Clean X D) (r : Frame X D) (f : Family) :
    disagree r f ↔ ¬Case.general.refute (domain r f) (constraints r f) := by
  simp only [disagree,each_clause_iff hc,Case.refute,mem_powerset]
  push_neg
  constructor
  · rintro ⟨v,hv⟩
    exact ⟨_,filter_subset ..,hv⟩
  · rintro ⟨E,he,h⟩
    obtain ⟨v,rfl⟩ := assignment_onto _ _ he
    exact ⟨v,h⟩

def checker (r : Frame X D) (f : Family) : Engine → Prop
  | .plain => False
  | .path => guess r f
  | .horn k => SignedHorn.decideSat k (domain r f) (constraints r f) = false
  | .counterexample => disagree r f

theorem checker_iff (hc : Clean X D) {b : Engine} {k : Case} (hb : b.kind = some k)
    (r : Frame X D) (f : Family) :
    checker r f b ↔ sense b (k.refute (domain r f) (constraints r f)) := by
  cases b <;> simp only [Engine.kind,Option.some.injEq] at hb
  · subst k; exact guess_correct hc _ _
  · subst k; rfl
  · subst k; exact disagree_iff hc _ _


def Program.run (b : Engine) (r : Frame X D) : Program → Prop
  | .check t w => sense b (if w then t.scan r else ¬t.scan r)
  | .both p q => branch b true (p.run b r) (q.run b r)
  | .either p q => branch b false (p.run b r) (q.run b r)
  | .cells f p => (select b f).eval univ (fun x => p.run b {r with x := some x})
  | .shifts f p => (select b f).eval univ (fun z => p.run b {r with z := some z})
  | .chooseA p => (select b .any).eval univ (fun a => p.run b {r with a := some a})
  | .chooseB p => (select b .any).eval univ (fun a => p.run b {r with b := some a})
  | .rows f s p => (select b f).eval (rowsAt r s) (fun t => p.run b {r with t := t})
  | .inner f s p => (select b f).eval (rowsAt r s) (fun u => p.run b {r with u := u})
  | .compare _ f => checker r f b

theorem select_iff {α : Type} (b : Engine) (f : Fold) (S : Finset α)
    (P Q : α → Prop) (h : ∀ a, P a ↔ sense b (Q a)) :
    (select b f).eval S P ↔ sense b (f.eval S Q) := by
  cases f <;> cases b <;> simp [h,sense,select,Fold.eval,Engine.reverse]

theorem select_exists {α : Type} [Fintype α] (b : Engine) (P Q : α → Prop)
    (h : ∀ a, P a ↔ sense b (Q a)) :
    (select b .any).eval univ P ↔ sense b (∃ i, Q i) := by
  simpa [Fold.eval] using select_iff b .any univ P Q h

theorem run_exec (hc : Clean X D) (b : Engine) (r : Frame X D) (p : Program)
    (h : p.uses b) : p.run b r ↔ sense b (p.exec r) := by
  induction p generalizing r with
  | check t w => simp only [Program.run,scan_iff hc,Program.exec]
  | both p q hp hq | either p q hp hq =>
    simp only [Program.uses] at h
    rw [Program.run,Program.exec]
    have h₁ := hp r h.1
    have h₂ := hq r h.2
    cases b <;> simp [h₁,h₂,sense,Engine.reverse,branch] <;> tauto
  | cells f p ih | shifts f p ih | rows f _ p ih | inner f _ p ih =>
    rw [Program.run,Program.exec]
    exact select_iff _ _ _ _ _ (fun _ => ih _ h)
  | chooseA p ih | chooseB p ih =>
    rw [Program.run,Program.exec]
    exact select_exists _ _ _ (fun _ => ih _ h)
  | compare k f =>
    exact checker_iff hc (show b.kind = some k from h) r f

end Grid.Scan
