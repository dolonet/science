import Grid.StaticExecFile
import Grid.StaticRunSpace

/-! A compile-time reservation for nested programs. The eleven
possible calls at an instruction are fixed before evaluating the
rectangle guard. This bound includes their signed-list operands. -/
namespace Grid.Physical.Static
open Scan Direct
open ScanDigits (SignedRow)
variable {a b c e g h m t B d : ℕ}
open Run
open Dispatch (Mark Stack)
variable (A : Input B d m t)

def tags : List Tag :=
  [.active,.edge false false,.edge true false,.edge false true,.edge true true,.empty,
    .update .horn,.update .dualHorn,.final .horn,.final .dualHorn,.image]

theorem tag_complete (k : Tag) : k ∈ tags := by
  rcases k with _|⟨(_|_),(_|_)⟩|_|⟨_|_⟩|⟨_|_⟩|_ <;> simp [tags]

abbrev Price := {a b : ℕ} → State a b → Family → ℕ
def noneDue : Price := fun _ _ => 0

def width (f : Price) : {a b : ℕ} → Script a b → ℕ
  | _,_,.equal x y => x.length+y.length
  | _,_,.consult r l => f r l
  | _,_,.flip p | _,_,.cells _ p | _,_,.rows _ p | _,_,.refs _ _ p => width f p
  | _,_,.fork _ p q => max (width f p) (width f q)
  | _,_,_ => 0

def demand (r : State a b) (l : Family) (i : Tag) :=
  let p := subroutine r l i
  a + i.extra + b + height p + width noneDue p

def calls : Price := fun r l => (tags.map (demand r l)).sum

theorem call_bound (r : State a b) (l : Family) (i : Tag) : demand r l i ≤ calls r l := by
  have hm := List.mem_map_of_mem (demand r l) (tag_complete i)
  exact List.single_le_sum (fun _ _ => Nat.zero_le _) _ hm

theorem child_width (f : Price) (u : Env a b m t) (p : Script a b) (k : Mark B)
    {q : Focus m t} (h : child A u p k = some q) : width f q.script ≤ width f p := by
  cases p <;> cases k <;> simp only [child] at h <;> try contradiction
  all_goals
    try (split at h <;> try contradiction)
    try (split at h <;> try contradiction)
  all_goals
    simp only [Option.some.injEq] at h
    subst q
    simp only [Focus.start,width]
    omega

theorem locate_width (f : Price) (p : Focus m t) (r : Stack B) (q : Focus m t)
    (h : locate A p r = some q) : width f q.script ≤ width f p.script := by
  induction r generalizing q with
  | nil =>
    have he := Option.some.inj (show some p = some q from h)
    subst q
    exact le_rfl
  | cons k r ih =>
    rw [locate_cons] at h
    cases he : locate A p r with
    | none => rw [he] at h; contradiction
    | some z =>
      rw [he] at h
      exact (child_width A f z.env z.script k h).trans (ih z he)

end Grid.Physical.Static
