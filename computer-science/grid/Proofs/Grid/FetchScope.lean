import Grid.FetchLocal

/-! No reachable comparison exceeds the static address bound.
The proof also covers paths ending on a failed lookup. -/
namespace Grid.Physical.Fetch
open Finset Succinct SuccinctCost Scan
open ScanDigits (SignedRow signedSum)
variable {d B : ℕ} {n : Fin d → ℤ}
variable {X : Finset (Point (Fin d))} {l : List (Raw (Fin d) B)}
variable {D : Tape X l} {k i j : ℕ}
variable {E : Tape (screen n) l}
variable {b : Engine}
variable {F : Book D}
open Wire Dispatch

def short (k : ℕ) : Op X l → Prop
  | .equal a c => a.length + c.length ≤ k
  | _ => True

def bounded (k : ℕ) : Code X l → Prop
  | .leaf v => short k v
  | .flip p => bounded k p
  | .fork _ p q => bounded k p ∧ bounded k q
  | .many _ _ p => ∀ j, bounded k (p j)

theorem lower_short (p : Plan X B i) (h : i ≤ k) : bounded k (lower l p) := by
  induction p with
  | bit => trivial
  | same a c hh => exact hh.trans (by omega)
  | flip _ ih => exact ih (by omega)
  | both _ _ a c => exact ⟨a (by omega),c (by omega)⟩
  | all _ _ ih => exact fun j => ih j (by omega)
  | lift ht _ ih => exact ih (ht.trans h)

theorem raw_short (P : Port F) (a : Fold) (p : RawIndex l → Code X l)
    (h : ∀ t, bounded k (p t)) : bounded k (Dispatch.raw P a p) := by
  rw [Dispatch.raw,bounded]
  intro j
  split
  · exact h _
  · trivial

theorem rows_short (P : Port F) (r : State X l) (a : Fold) (s : Source)
    (p : Link X l → Code X l) (h : ∀ t, bounded k (p t)) (hk : 17 ≤ k) :
    bounded k (Dispatch.rows P r a s p) := by
  cases s with
  | input => exact raw_short P a _ (fun t => h (some (.inl t)))
  | proposed =>
    rw [Dispatch.rows,Dispatch.pairs,bounded]
    intro x
    rw [bounded]
    intro y
    cases a <;> exact ⟨lower_short (allowedShift P r (x,y)) hk,h _⟩

theorem compile_short (P : Port F) (b : Engine) (r : State X l) (p : Program)
    (h : rank p ≤ k) : bounded k (Dispatch.compile P b r p) := by
  induction p generalizing r with
  | check _ _ => exact lower_short _ h
  | both _ _ a c | either _ _ a c =>
    rw [rank] at h
    rw [Dispatch.compile,bounded]
    exact ⟨a _ (by omega),c _ (by omega)⟩
  | cells _ _ ih =>
    rw [rank] at h
    exact fun j => ih {r with x := some j} (by omega)
  | shifts _ _ ih =>
    rw [rank] at h
    exact fun i j => ih {r with z := some (i,j)} (by omega)
  | chooseA _ ih | chooseB _ ih =>
    rw [rank] at h
    rw [Dispatch.compile]
    apply raw_short
    intro t; exact ih _ (by omega)
  | rows _ _ _ ih | inner _ _ _ ih =>
    rw [rank] at h
    rw [Dispatch.compile]
    exact rows_short _ _ _ _ _ (fun t => ih _ (by omega)) (by omega)
  | compare _ _ => trivial

theorem down_short {p q : Code X l} {a : Mark B} (h : bounded k p)
    (he : down p a = some q) : bounded k q := by
  cases p <;> cases a <;> simp only [down,Option.some.injEq] at he <;>
    try contradiction
  · subst q; exact h
  · subst q; exact h.1
  · subst q; exact h.2
  split at he <;> simp only [Option.some.injEq] at he
  · subst q; exact h _

theorem located_short {p q : Code X l} {r : Stack B} (h : bounded k p)
    (he : Dispatch.locate p r = some q) : bounded k q := by
  induction r generalizing q with
  | nil => exact (Option.some.inj he) ▸ h
  | cons a r ih =>
    rw [Dispatch.locate] at he
    cases he' : Dispatch.locate p r with
    | none => rw [he'] at he; contradiction
    | some t => rw [he'] at he; exact down_short (ih he') he

theorem reload_short {P : Port F} {p q : Node X l} {r : Stack B}
    (h : bounded k (code P p)) (he : (reload P p r).value = some q) :
    bounded k (code P q) := by
  apply located_short (r:=r) h
  rw [← (reload_spec P p r).1,he]; rfl

end Grid.Physical.Fetch
