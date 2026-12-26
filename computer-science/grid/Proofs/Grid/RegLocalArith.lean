import Grid.RegLocalWords

/-! Continuations inside the actual arithmetic loops. Their numeric
fuel has a word representation at each step. The carry pass of an
individual addition or subtraction has its own digit state. -/
namespace Grid.RegLocal
open Grid.CircuitRun

structure ProductFrame (w : ℕ) where
  factor : Word w
  fuel : ℕ
  accumulator : Word w

def ProductFrame.payload {w : ℕ} (f : ProductFrame w) : List Bool :=
  serializeWords [f.factor,word w f.fuel,f.accumulator]

def ProductFrame.result {w : ℕ} (f : ProductFrame w) : Option (Word w) :=
  f.factor.mulLoop f.fuel f.accumulator

def ProductFrame.tick {w : ℕ} (f : ProductFrame w) : Option (ProductFrame w) :=
  match f.fuel with
  | 0 => none
  | j+1 => (f.accumulator.add f.factor).map (fun a => ⟨f.factor,j,a⟩)

theorem product_step {w : ℕ} (f : ProductFrame w) :
    f.result = if f.fuel = 0 then some f.accumulator else f.tick.bind ProductFrame.result := by
  obtain ⟨factor,j,a⟩ := f
  cases j with
  | zero => rfl
  | succ j =>
    cases h : a.add factor <;>
      simp [ProductFrame.result,ProductFrame.tick,Word.mulLoop,h,Option.map]

theorem product_frame {w : ℕ} (f : ProductFrame w) {g : ProductFrame w}
    (h : f.tick = some g) (hf : f.fuel < 2^w) :
    g.fuel < 2^w ∧ f.fuel = g.fuel+1 ∧ g.payload.length = 3*w := by
  obtain ⟨a,j,s⟩ := f
  cases j with
  | zero => simp [ProductFrame.tick] at h
  | succ j =>
    cases ha : s.add a with
    | none => simp [ProductFrame.tick,ha,Option.map] at h
    | some t =>
      simp only [ProductFrame.tick,ha,Option.map,Option.some.injEq] at h
      rw [← h]
      exact ⟨(Nat.lt_succ_self _).trans hf,rfl,by rw [ProductFrame.payload,serializeWords_length]; rfl⟩

structure DivisionFrame (w : ℕ) where
  divisor : Word w
  fuel : ℕ
  quotient : Word w
  residue : Word w

def DivisionFrame.payload {w : ℕ} (f : DivisionFrame w) : List Bool :=
  serializeWords [f.divisor,word w f.fuel,f.quotient,f.residue]

def DivisionFrame.continues {w : ℕ} (f : DivisionFrame w) : Bool :=
  (decide (f.fuel ≠ 0)) && f.divisor.le f.residue

def DivisionFrame.result {w : ℕ} (f : DivisionFrame w) : Option (Word w × Word w) :=
  f.divisor.divLoop f.fuel f.residue f.quotient

def DivisionFrame.tick {w : ℕ} (f : DivisionFrame w) : Option (DivisionFrame w) :=
  match f.fuel with
  | 0 => none
  | j+1 =>
    if f.divisor.le f.residue then do
      let r ← f.residue.sub f.divisor
      let q ← f.quotient.add (word w 1)
      some ⟨f.divisor,j,q,r⟩
    else none

theorem division_step {w : ℕ} (f : DivisionFrame w) :
    f.result = if f.continues then f.tick.bind DivisionFrame.result else some (f.quotient,f.residue) := by
  obtain ⟨d,j,q,r⟩ := f
  cases j with
  | zero => rfl
  | succ j =>
    by_cases h : d.le r = true
    · simp only [DivisionFrame.result,DivisionFrame.continues,DivisionFrame.tick,
        Word.divLoop,word_eq,decide_eq_true_eq.mpr (Nat.succ_ne_zero j),Bool.true_and,if_pos h]
      cases he : r.sub d <;> cases hf : q.add (Word.ofNat w 1) <;>
        simp [Bind.bind,Option.bind,he,hf,DivisionFrame.result]
    · simp only [DivisionFrame.result,DivisionFrame.continues,DivisionFrame.tick,Word.divLoop,
        decide_eq_true_eq.mpr (Nat.succ_ne_zero j),Bool.true_and,if_neg h]

end Grid.RegLocal
