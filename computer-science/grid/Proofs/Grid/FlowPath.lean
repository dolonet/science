import Grid.FlowCompile

/-! Consume one tagged cursor choice per step. Once the second path
returns to its starting literal the success state is absorbing. Thus
each successful short transcript has an extension to a fixed block.
Neither the prefix consumed so far nor the remaining path is stored. -/
namespace Grid.Physical
open Finset Succinct SuccinctCost Scan
open ScanDigits (SignedRow signedSum)
variable {d B : ℕ} {n : Fin d → ℤ}
variable {X : Finset (Point (Fin d))} {l : List (Raw (Fin d) B)}
variable {D : Tape X l} {k i j : ℕ}
variable {E : Tape (screen n) l}
variable {b : Engine}

def pathScan (w : IndexedWalkChecks X) :
    ℕ → WalkRegisters X → List (IndexedChoice X) → WalkRegisters X × List (IndexedChoice X)
  | 0, t, s => (t,s)
  | _+1, t, [] => (t,[])
  | m+1, t, a::s => pathScan w m (w.feed t a) s

theorem pathScan_spec (w : IndexedWalkChecks X) (m : ℕ)
    (t : WalkRegisters X) (s : List (IndexedChoice X)) :
    pathScan w m t s = (w.run t (s.take m),s.drop m) := by
  induction m generalizing t s with
  | zero => simp [pathScan,IndexedWalkChecks.run]
  | succ m ih =>
    cases s with
    | nil => simp [pathScan,IndexedWalkChecks.run]
    | cons a s => exact ih _ _

theorem absorbing (w : IndexedWalkChecks X) (t : WalkRegisters X)
    (h : IndexedWalkChecks.accepted t = true) (s : List (IndexedChoice X)) :
    IndexedWalkChecks.accepted (w.run t s) = true := by
  cases t with
  | inr _ => contradiction
  | inl a =>
    simp [IndexedWalkChecks.accepted] at h
    subst a
    induction s with
    | nil => rfl
    | cons _ _ ih => exact ih

def pathBlock (w : IndexedWalkChecks X) : ReaderStep (IndexedChoice X) := fun s =>
  let m := 2*w.fuel.val+3
  let a := pathScan w m w.initial s
  (IndexedWalkChecks.accepted a.1,a.2.drop (4*X.card+3-m))

theorem pathBlock_eq (w : IndexedWalkChecks X) (s : List (IndexedChoice X)) :
    pathBlock w s = (IndexedWalkChecks.accepted (w.run w.initial (s.take (2*w.fuel.val+3))),
      s.drop (4*X.card+3)) := by
  have hh : 2*w.fuel.val+3 ≤ 4*X.card+3 := by have := w.fuel.isLt; omega
  simp only [pathBlock,pathScan_spec,List.drop_drop,Nat.sub_add_cancel hh]

theorem pathBlock_exact (w : IndexedWalkChecks X) (a : Bool)
    (h : (∃ cs : List (IndexedChoice X), cs.length ≤ 2*w.fuel.val+3 ∧
        IndexedWalkChecks.accepted (w.run w.initial cs) = true) ↔ a = true) :
    ReaderStep.Exact (pathBlock w) a (4*X.card+3) := by
  have hs (s : List (IndexedChoice X)) (ha : (pathBlock w s).1 = true) : a = true := by
    rw [pathBlock_eq] at ha
    exact h.mp ⟨_,by rw [List.length_take]; exact min_le_left _ _,ha⟩
  refine ⟨hs,?_⟩
  have hh : 2*w.fuel.val+3 ≤ 4*X.card+3 := by have := w.fuel.isLt; omega
  by_cases ha : a = true
  · obtain ⟨cs,hcs,hw⟩ := h.mpr ha
    let t := cs ++ List.replicate (4*X.card+3-cs.length) (none : IndexedChoice X)
    have ht : t.length = 4*X.card+3 := by simp [t]; omega
    refine ⟨t,ht,fun s => ?_⟩
    rw [pathBlock_eq,← ht,List.drop_left,ha]
    refine Prod.ext ?_ rfl
    change IndexedWalkChecks.accepted (w.run w.initial ((t++s).take (2*w.fuel.val+3))) = true
    rw [← Nat.add_sub_of_le hcs]
    dsimp only [t]
    rw [List.append_assoc,List.take_append,IndexedWalkChecks.run,List.foldl_append]
    exact absorbing w _ hw _
  · let t := List.replicate (4*X.card+3) (none : IndexedChoice X)
    have ht : t.length = 4*X.card+3 := List.length_replicate ..
    refine ⟨t,ht,fun s => Prod.ext ?_ ?_⟩
    · exact Bool.eq_iff_iff.mpr ⟨hs _,fun hx => (ha hx).elim⟩
    · rw [pathBlock_eq,← ht,List.drop_left]

end Grid.Physical
