import Grid.ComplexityProjection

/-! # Section 7.2. Explicit output indices and wires for the 3-CNF gadget

A literal is recorded by its incidence vector over the signed variables.
A clause has three slots. In the output each triple lists the three
assignments forbidden by a conjunction of the DNF. Thus (i,b) in a slot
requires the value different from b at i.
-/
namespace Grid.Complexity.Projection
open Finset ThreeSAT

abbrev Slot := Option Bool
abbrev Form (s : Shape) := Formula s.1 s.2
abbrev Port (s : Shape) := Fin s.2 × Slot × Literal s.1
variable {m k : ℕ}

def select (c : Clause m) : Slot → Literal m
  | none => c.1
  | some false => c.2.1
  | some true => c.2.2

def incidences (s : Shape) (F : Form s) (i : Port s) :=
  decide (select (F i.1) i.2.1 = i.2.2)

theorem faithful (s : Shape) : Function.Injective (incidences s) := by
  intro F G he
  have hh (i : Fin s.2) (j : Slot) : select (G i) j = select (F i) j := by
    have := congrFun he (i,j,select (F i) j)
    simpa [incidences] using this
  funext i
  exact Prod.ext (hh i none).symm
    (Prod.ext (hh i (some false)).symm (hh i (some true)).symm)

abbrev M (m k : ℕ) := m + 3*k + 4
def expand (s : Shape) : Shape := (N s.1 s.2,M s.1 s.2)

/-- The first block has m+k+2 clauses, then come two endpoint clauses,
then two rows of the gadget for each original clause. -/
def sourceIndex (m k : ℕ) (i : Fin (M m k)) : Ix m k :=
  if h : i.val < m+k+2 then .inl ⟨_,h⟩
  else if h2 : i.val < m+k+4 then .inr (.inl (decide (i.val = m+k+3)))
  else .inr (.inr (⟨(i.val-(m+k+4))/2,by have := i.isLt; unfold M at this; omega⟩,
    decide ((i.val-(m+k+4))%2 = 1)))

theorem source_surjective (m k : ℕ) : Function.Surjective (sourceIndex m k) := by
  rintro (i|b|⟨j,b⟩)
  · refine ⟨⟨i.val,by unfold M; omega⟩,?_⟩
    simp [sourceIndex,i.isLt]
  · cases b with
    | false =>
      refine ⟨⟨m+k+2,by unfold M; omega⟩,?_⟩
      simp [sourceIndex]
    | true =>
      refine ⟨⟨m+k+3,by unfold M; omega⟩,?_⟩
      simp [sourceIndex]
  · let i := m+k+4 + 2*j.val + (if b then 1 else 0)
    have h : i < M m k := by dsimp only [i,M]; split <;> omega
    refine ⟨⟨i,h⟩,?_⟩
    have h1 : ¬ i < m+k+2 := by dsimp only [i]; omega
    have h2 : ¬ i < m+k+4 := by dsimp only [i]; omega
    simp only [sourceIndex,dif_neg h1,dif_neg h2,Sum.inr.injEq,Prod.mk.injEq]
    constructor
    · apply Fin.ext
      dsimp only [i]
      split <;> omega
    · cases b <;> simp [i]
      omega

def emit (s : Shape) (F : Form s) : Form (expand s) :=
  fun i => clauses F (sourceIndex s.1 s.2 i)

abbrev Letter (m k : ℕ) := Literal (N m k) ⊕ Fin k × Slot

def link (m k : ℕ) : Ix m k → Slot → Letter m k
  | .inl _, none => .inl (z m k,true)
  | .inl i, some _ => .inl (i.succ,false)
  | .inr (.inl _), none => .inl (z m k,false)
  | .inr (.inl false), some _ => .inl (w m k,true)
  | .inr (.inl true), some _ => .inl (u m k,false)
  | .inr (.inr (_,false)), none => .inl (z m k,false)
  | .inr (.inr (j,false)), some false => .inr (j,none)
  | .inr (.inr (j,false)), some true => .inl (aux m j,true)
  | .inr (.inr (j,true)), none => .inl (aux m j,false)
  | .inr (.inr (j,true)), some b => .inr (j,some b)

def symbol (F : Formula m k) : Letter m k → Literal (N m k)
  | .inl l => l
  | .inr (j,r) => liftLit k (select (F j) r)

theorem select_link (F : Formula m k) (i : Ix m k) (r : Slot) :
    select (clauses F i) r = symbol F (link m k i r) := by
  rcases i with i|b|⟨j,b⟩
  · rcases r with _|(_|_) <;> rfl
  · cases b <;> rcases r with _|(_|_) <;> rfl
  · cases b <;> rcases r with _|(_|_) <;> rfl

def symbolRoute (s : Shape) (q : Letter s.1 s.2) (l : Literal (N s.1 s.2)) :
    Wire (Port s) :=
  match q with
  | .inl c => .inl (decide (c = l))
  | .inr (j,r) =>
    if h : 2 ≤ l.1.val ∧ l.1.val-2 < s.1 then
      .inr (j,r,⟨_,h.2⟩,l.2)
    else .inl false

theorem symbol_realizes (s : Shape) (F : Form s) (q : Letter s.1 s.2)
    (l : Literal (N s.1 s.2)) :
    decide (symbol F q = l) = read (incidences s F) (symbolRoute s q l) := by
  rcases q with c|⟨j,r⟩
  · rfl
  · simp only [symbol,symbolRoute]
    split
    · rename_i h
      simp only [read,incidences,liftLit,Prod.mk.injEq,old]
      apply decide_eq_decide.mpr
      rw [Prod.ext_iff,Prod.ext_iff]
      apply and_congr_left
      intro _
      rw [← Fin.val_inj,← Fin.val_inj]
      dsimp only
      omega
    · rename_i h
      change decide _ = false
      rw [decide_eq_false_iff_not]
      intro he
      have hh := congrArg (fun p => p.1.val) he
      simp only [liftLit,old] at hh
      have := (select (F j) r).1.isLt
      omega

def clauseRoute (s : Shape) (p : Port (expand s)) : Wire (Port s) :=
  symbolRoute s (link s.1 s.2 (sourceIndex s.1 s.2 p.1) p.2.1) p.2.2

theorem clause_realizes (s : Shape) (F : Form s) (p : Port (expand s)) :
    incidences _ (emit s F) p = read (incidences s F) (clauseRoute s p) := by
  simp only [incidences,emit,select_link,clauseRoute]
  exact symbol_realizes s F _ _

end Grid.Complexity.Projection

