import Grid.PhysicalCounter

/-! Indexed witnesses for the outer scan. A mixed comparison now
gets either a bounded walk input, a propagation pass, or an indexed
bit vector. The strategy is used only in the existential specification. -/
namespace Grid.Physical
open Finset Succinct SuccinctCost Scan
open ScanDigits (SignedRow signedSum)
variable {d B : ℕ} {n : Fin d → ℤ}
variable {X : Finset (Point (Fin d))} {l : List (Raw (Fin d) B)}
variable {D : Tape X l} {k i j : ℕ}

open Signed
abbrev PathInput (X : Finset (Point (Fin d))) :=
  {cs : List (IndexedChoice X) // cs.length ≤ 4*X.card+3}

def traceOK (F : Book D) (r : Reg X l) (f : Family) (cs : PathInput X) :=
  let w := machine F r f
  decide (cs.val.length ≤ 2*w.fuel.val+3) &&
    IndexedWalkChecks.accepted (w.run w.initial cs.val)

def Witness (X : Finset (Point (Fin d))) : Engine → Type
  | .plain | .horn _ => Unit
  | .path => PathInput X
  | .counterexample => Fin X.card → Bool

def cost : Engine → ℕ
  | .counterexample => clauseGrade 17
  | _ => 1

def leaf (F : Book D) (r : Reg X l) (f : Family) :
    (b : Engine) → Witness X b → Plan X B (cost b)
  | .plain, _ => .bit false
  | .horn k, _ => .bit (!SignedHorn.decideSat k (domain r.frame f) (constraints r.frame f))
  | .path, cs => .bit (traceOK F r f cs)
  | .counterexample, v => ticket F r f v

variable {E : Tape (screen n) l}

theorem trace_hit (hn : ∀ i, 1 ≤ n i) (F : Book E) (r : Reg (screen n) l) (f : Family) :
    (∃ cs, traceOK F r f cs = true) ↔ guess r.frame f := by
  have hw := path_spec hn F r f
  dsimp only at hw
  rw [← hw]
  have h : 2*(machine F r f).fuel.val+3 = 4*(domain r.frame f).card+3 := by
    change 2*(fuel F r f).val+3 = _
    rw [fuel_spec hn F]
    omega
  simp only [traceOK,h,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · exact fun ⟨cs,hcs⟩ => ⟨cs.val,hcs⟩
  · rintro ⟨cs,hcs,ha⟩
    have := card_le_card (domain_sub r.frame f)
    exact ⟨⟨cs,by omega⟩,hcs,ha⟩

theorem leaf_hit (hn : ∀ i, 1 ≤ n i) (F : Book E) (r : Reg (screen n) l)
    (f : Family) (b : Engine) :
    (∃ v, (leaf F r f b v).answer E = true) ↔ checker r.frame f b := by
  cases b with
  | plain => simp [leaf,bit_answer,checker]
  | horn k => simp [leaf,bit_answer,Witness,checker]
  | path => exact trace_hit hn F r f
  | counterexample => exact ticket_spec hn F r f

abbrev Choices (X : Finset (Point (Fin d))) (l : List (Raw (Fin d) B)) (b : Engine) :=
  Reg X l → Family → Witness X b

def used (F : Book D) (b : Engine) (u : Choices X l b) :=
  fun r f => leaf F r f b (u r f)

def run (F : Book D) (p : Program) (b : Engine) (u : Choices X l b) :=
  compile F b (used F b u) (blank X l) p

theorem witness_exists (X : Finset (Point (Fin d))) (b : Engine) : Nonempty (Witness X b) := by
  cases b with
  | plain | horn _ => exact ⟨()⟩
  | path => exact ⟨⟨[],by simp⟩⟩
  | counterexample => exact ⟨fun _ => false⟩

theorem run_spec (hn : ∀ i, 1 ≤ n i) (F : Book E) (p : Program) (b : Engine) :
    (∃ u, (run F p b u).answer E = true) ↔ accepts E p b := by
  classical
  have aux (r : Reg (screen n) l) (f : Family) :
      ∃ v, (leaf F r f b v).answer E = true ↔ checker r.frame f b := by
    by_cases h : checker r.frame f b
    · obtain ⟨v,hv⟩ := (leaf_hit hn F r f b).mpr h
      exact ⟨v,iff_of_true hv h⟩
    · obtain ⟨v⟩ := witness_exists (screen n) b
      exact ⟨v,⟨fun hv => (leaf_hit hn F r f b).mp ⟨v,hv⟩,fun hc => (h hc).elim⟩⟩
  choose v hv using aux
  let g : Leaf (screen n) l := fun r f => (used F b v r f).answer E
  have h := read_spec E b g hv (blank (screen n) l) p
  rw [accepts_iff]
  refine ⟨?_,fun hp => ⟨v,by rw [run,compile_read hn]; exact h.mpr hp⟩⟩
  rintro ⟨u,hu⟩
  rw [run,compile_read hn] at hu
  apply h.mp
  apply read_mono E b _ g _ _ _ hu
  exact fun r f ht => (hv r f).mpr ((leaf_hit hn F r f b).mp ⟨u r f,ht⟩)

end Grid.Physical
