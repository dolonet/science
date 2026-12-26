import Grid.HornTransfer

/-! Materialized assignment vectors. Each round reads only its
predecessor and builds one Boolean entry for each screen cell. -/
namespace Grid.Physical
open Finset Succinct SuccinctCost Scan
open ScanDigits (SignedRow signedSum)
variable {d B : ℕ} {n : Fin d → ℤ}
variable {X : Finset (Point (Fin d))} {l : List (Raw (Fin d) B)}
variable {D : Tape X l} {k i j : ℕ}
open SignedHorn Implication
open Isolation (Term)

abbrev Vec (X : Finset (Point (Fin d))) := {v : List Bool // v.length = X.card}

def fill (x : Fin X.card → Bool) : Vec X := ⟨List.ofFn x,List.length_ofFn _⟩
def atBit (v : Vec X) (j : Fin X.card) := v.val.get (j.cast v.property.symm)

theorem read_fill (v : Fin X.card → Bool) (j : Fin X.card) :
    atBit (X:=X) (fill (X:=X) v) j = v j := by simp [atBit,fill,List.get_ofFn]

def selected (D : Tape X l) (r : Reg X l) (f : Family) (v : Vec X) :=
  assignment r.frame f (expandVector D (atBit (X:=X) v))

theorem selected_at (D : Tape X l) (r : Reg X l) (f : Family) (v : Vec X)
    (j : Fin X.card) :
    coords D j ∈ selected D r f v ↔
      coords D j ∈ domain r.frame f ∧ atBit (X:=X) v j = true := by
  rw [selected,assignment,mem_filter]
  apply and_congr Iff.rfl
  constructor
  · rintro ⟨h,hv⟩
    have he : (⟨coords D j,h⟩ : ↥X) = D.cell j := rfl
    rwa [he,expandVector,locate_at] at hv
  · intro h
    refine ⟨(D.cell j).property,?_⟩
    change atBit (X:=X) v (locate D (D.cell j)).val = true
    rwa [locate_at]

def update (F : Book D) (r : Reg X l) (f : Family) (kind : Kind)
    (v : Vec X) (j : Fin X.card) : Plan X B 38 :=
  .lift (by decide)
    (.both (startAt F r f j)
      (alt (.bit (atBit (X:=X) v j))
        (reason F r f (bodyTest F r f (atBit (X:=X) v) kind) (excludeAt j kind))))

def iterate (F : Book D) (r : Reg X l) (f : Family) (kind : Kind) : ℕ → Vec X
  | 0 => fill (fun _ => false)
  | m+1 =>
    let v := iterate F r f kind m
    fill (fun j => (update F r f kind v j).answer D)

variable {E : Tape (screen n) l}

theorem update_spec (hn : ∀ i, 1 ≤ n i) (F : Book E) (r : Reg (screen n) l)
    (f : Family) (kind : Kind) (v : Vec (screen n)) (j : Fin (screen n).card) :
    (update F r f kind v j).answer E = true ↔
      coords E j ∈ advance (domain r.frame f) (convert (domain r.frame f) (constraints r.frame f) kind)
        (selected E r f v) := by
  have ha := start_spec hn F r f (E.cell j,false)
  rw [start_value] at ha
  rw [update,lift_answer,both_answer,ha,alt_hit,bit_answer,
    reason_spec hn F r f _ _ _ _ (body_meaning hn F r f _ _) (exclude_meaning hn E j kind),
    trigger_equiv,mem_advance,selected_at]
  simp only [selected,coords]
  tauto

theorem iterate_spec (hn : ∀ i, 1 ≤ n i) (F : Book E) (r : Reg (screen n) l)
    (f : Family) (kind : Kind) (m : ℕ) :
    selected E r f (iterate F r f kind m) =
      closure (domain r.frame f) (convert (domain r.frame f) (constraints r.frame f) kind) m := by
  let Y := domain r.frame f
  let C := convert Y (constraints r.frame f) kind
  induction m with
  | zero =>
    simp [selected,assignment,iterate,expandVector,read_fill,closure]
  | succ m ih =>
    rw [closure,← ih]
    ext x
    have hs : selected E r f (iterate F r f kind m) ⊆ Y := filter_subset ..
    have ha := advance_subset (C:=C) hs
    by_cases h : x ∈ Y
    · obtain ⟨j,rfl⟩ : ∃ j, coords E j = x := by
        obtain ⟨j,hj⟩ := E.complete.2 ⟨x,domain_sub _ _ h⟩
        exact ⟨j,congrArg Subtype.val hj⟩
      rw [selected_at,iterate,read_fill,update_spec hn]
      exact and_iff_right h
    · exact iff_of_false (fun hx => h (mem_filter.mp hx).1) (fun hx => h (ha hx))

end Grid.Physical
