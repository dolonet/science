import Grid.ScanLocal

/-! A tail scan counts the active cells. The number of unit axes
does not enter the counter bound. -/
namespace Grid.Scan
open Finset Succinct SuccinctCost
open Isolation (Term)
variable {ι : Type} [Fintype ι] [DecidableEq ι] {B : ℕ}
variable {X : Finset (Point ι)} {l : List (Raw ι B)}

def tally (p : ℕ → Bool) (c : ℕ) : ℕ → ℕ
  | 0 => c
  | i+1 => tally p (c + if p i then 1 else 0) i

theorem tally_spec (p : ℕ → Bool) (c m : ℕ) :
    tally p c m = c + ((Finset.range m).filter (fun i => p i)).card := by
  induction m generalizing c with
  | zero => simp [tally]
  | succ i ih =>
    rw [tally,ih,range_succ,filter_insert]
    have hn : i ∉ (Finset.range i).filter (fun j => p j) := by simp
    split <;> simp_all [card_insert_of_not_mem hn]
    omega

def activeBit (d : Tape X l) (r : Reg X l) (f : Family) (i : ℕ) :=
  if h : i < X.card then inside d r f (d.cell ⟨i,h⟩).val else false

def activeSize (d : Tape X l) (r : Reg X l) (f : Family) :=
  tally (activeBit d r f) 0 X.card

theorem active_size (d : Tape X l) (r : Reg X l) (f : Family) :
    activeSize d r f = (domain r.frame f).card := by
  rw [activeSize,tally_spec,zero_add]
  let S := (Finset.range X.card).filter (fun i => activeBit d r f i)
  have lim (i : ℕ) (h : i ∈ S) : i < X.card := mem_range.mp (mem_filter.mp h).1
  apply Finset.card_bij (fun i hi => (d.cell ⟨i,lim i hi⟩).val)
  · intro i hi
    have h := (mem_filter.mp hi).2
    simpa [activeBit,lim i hi,inside_spec] using h
  · intro i hi j hj eq
    exact congrArg Fin.val (d.complete.1 (Subtype.ext eq))
  · intro x hx
    obtain ⟨i,hi⟩ := d.complete.2 ⟨x,domain_sub _ _ hx⟩
    refine ⟨i.val,mem_filter.mpr ⟨mem_range.mpr i.isLt,?_⟩,?_⟩
    · simp [activeBit,inside_spec,hi,hx]
    · exact congrArg Subtype.val hi

end Grid.Scan
