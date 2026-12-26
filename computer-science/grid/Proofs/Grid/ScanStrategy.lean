import Grid.ScanRead

/-! A strategy describes which local choices were made. It is
quantified in the acceptance theorem. At execution time a call reads
only the choices at that comparison. Positivity allows successful
local witnesses to be reused on repeated calls. -/
namespace Grid.Scan
open Finset Succinct SuccinctCost
open Isolation (Term)
variable {ι : Type} [Fintype ι] [DecidableEq ι] {B : ℕ}
variable {X : Finset (Point ι)} {l : List (Raw ι B)}

abbrev Policy (X : Finset (Point ι)) (l : List (Raw ι B)) (b : Engine) :=
  Reg X l → Family → Ticket X b

def query (d : Tape X l) (b : Engine) (u : Policy X l b) : Leaf X l :=
  fun r f => compareAt d r f b (u r f)

theorem ticket_exists (X : Finset (Point ι)) (b : Engine) : Nonempty (Ticket X b) := by
  cases b with
  | plain | horn _ => exact ⟨()⟩
  | path => exact ⟨⟨[],by simp⟩⟩
  | counterexample => exact ⟨fun _ => false⟩

theorem maximal_policy (d : Tape X l) (b : Engine) :
    ∃ u : Policy X l b, ∀ r f, query d b u r f = true ↔ checker r.frame f b := by
  classical
  have aux (r : Reg X l) (f : Family) :
      ∃ t, compareAt d r f b t = true ↔ checker r.frame f b := by
    by_cases h : checker r.frame f b
    · obtain ⟨t,ht⟩ := (compare_hit d r f b).mpr h
      exact ⟨t,iff_of_true ht h⟩
    · obtain ⟨t⟩ := ticket_exists X b
      exact ⟨t,⟨fun ht => (compare_hit d r f b).mp ⟨t,ht⟩,fun hc => (h hc).elim⟩⟩
  choose u hu using aux
  exact ⟨u,hu⟩

def blank (X : Finset (Point ι)) (l : List (Raw ι B)) : Reg X l :=
  ⟨none,none,none,none,none,none⟩

def accepts (d : Tape X l) (p : Program) (b : Engine) :=
  ∃ u, p.read d b (query d b u) (blank X l) = true

theorem accepts_iff (d : Tape X l) (p : Program) (b : Engine) :
    accepts d p b ↔ p.run b (emptyFrame X (prune (input l))) := by
  obtain ⟨v,hv⟩ := maximal_policy d b
  have h := read_spec d b _ hv (blank X l) p
  refine ⟨?_,fun hp => ⟨v,h.mpr hp⟩⟩
  rintro ⟨u,hu⟩
  apply h.mp
  apply read_mono d b (query d b u) _ _ _ _ hu
  exact fun r f ht => (hv r f).mpr ((compare_hit d r f b).mp ⟨u r f,ht⟩)

def directRead (d : Tape X l) (p : Program) (b : Engine) (t : Ticket X b) :=
  p.read d b (query d b (fun _ _ => t)) (blank X l)

theorem fixed_ticket (d : Tape X l) (p : Program) (b : Engine) (t : Ticket X b)
    (ht : ∀ s : Ticket X b, s = t) :
    directRead d p b t = true ↔ accepts d p b := by
  refine ⟨fun h => ⟨fun _ _ => t,h⟩,?_⟩
  rintro ⟨u,hu⟩
  have he : u = fun _ _ => t := by funext r f; exact ht _
  rw [he] at hu
  exact hu

end Grid.Scan
