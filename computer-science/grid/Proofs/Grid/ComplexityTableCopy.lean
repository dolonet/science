import Grid.ComplexityProjection

/-! # Section 7.3. A projection from Min-DNF with binary budgets

A table block is followed by a little-endian bit string representing the
threshold. All threshold bits are copied verbatim, including leading zeros.
Only assignments with both endpoints set consume an input table bit.
-/
namespace Grid.Complexity.Projection
open Finset Row

abbrev TableData (s : Shape) := (Image s.1 → Bool) × (Fin s.2 → Bool)
abbrev TablePort (s : Shape) := Image s.1 ⊕ Fin s.2

def tableBits (s : Shape) (x : TableData s) : TablePort s → Bool
  | .inl a => x.1 a
  | .inr i => x.2 i

theorem table_faithful (s : Shape) : Function.Injective (tableBits s) := by
  intro x y he
  exact Prod.ext (funext fun i => congrFun he (.inl i))
    (funext fun i => congrFun he (.inr i))

def value {k : ℕ} (b : Fin k → Bool) : ℕ :=
  ∑ i, if b i then 2^i.val else 0

noncomputable def asTable {s : Shape} (x : TableData s) :=
  rowTable (fun a => x.1 a = true)

def tableProblem (decideInstance : ℕ → Finset (Finset Point) → ℕ → Prop) : Problem where
  Data := TableData
  Port := TablePort
  finite _ := inferInstance
  bits := tableBits
  faithful := table_faithful
  yes s x := decideInstance s.1 (asTable x) (value x.2)

def minimum := tableProblem GridDNF

def budget (full : Bool) :=
  tableProblem (fun n f k => Certificate.Dictionary (cells n) full f k)

def enlarge (s : Shape) : Shape := (s.1+2,s.2)

def insertBits (s : Shape) (x : TableData s) : TableData (enlarge s) :=
  (fun a => a (0 : Fin (s.1+2)) && a (Fin.last (s.1+1)) && x.1 (inside a), x.2)

def tableRoute (s : Shape) : TablePort (enlarge s) → Wire (TablePort s)
  | .inl a => if a (0 : Fin (s.1+2)) && a (Fin.last (s.1+1)) then .inr (.inl (inside a)) else .inl false
  | .inr i => .inr (.inr i)

theorem table_realizes (s : Shape) (x : TableData s) (j : TablePort (enlarge s)) :
    tableBits _ (insertBits s x) j = read (tableBits _ x) (tableRoute s j) := by
  rcases j with a|i
  · simp only [tableBits,insertBits,tableRoute]
    cases a (0 : Fin (s.1+2)) <;> cases a (Fin.last (s.1+1)) <;> rfl
  · rfl

theorem table_size (s : Shape) (d) :
    span (tableProblem d) s = s.1+s.2+1+(2^s.1+s.2) := by
  change _ + Fintype.card (TablePort s) = _
  rw [Fintype.card_sum,table_card,Fintype.card_fin]

theorem table_bound (full : Bool) (s : Shape) :
    span (budget full) (enlarge s) ≤ 4 * span minimum s := by
  rw [budget,minimum,table_size,table_size]
  simp only [enlarge,pow_add]
  omega

theorem table_correct (full : Bool) (s : Shape) (x : TableData s) :
    (budget full).yes (enlarge s) (insertBits s x) ↔ minimum.yes s x := by
  let f : FunctionOn s.1 := fun a => x.1 a = true
  have he : asTable (insertBits s x) = rowTable (guarded f) := by
    unfold asTable
    congr 1
    funext a
    apply propext
    simp [insertBits,guarded,bothEnds,f]
  change Certificate.Dictionary (cells (s.1+2)) full (asTable (insertBits s x)) (value x.2) ↔
    GridDNF s.1 (rowTable f) (value x.2)
  rw [he,finite_minDNF,dnf_equiv]

def tableCopy (full : Bool) : Copy minimum (budget full) where
  reduction := {
    shape := enlarge
    map := insertBits
    correct := table_correct full
    bounded := ⟨4,1,fun s => by rw [pow_one]; exact table_bound full s⟩
  }
  route := tableRoute
  realizes := table_realizes

theorem table_transfer (full : Bool) {R : Criterion} {K : Problem → Prop}
    (hr : StableAt R (tableCopy full)) (h : HardFor R K minimum) :
    HardFor R K (budget full) :=
  transfer (tableCopy full) hr h

end Grid.Complexity.Projection

