import Grid.FixedCheckBody

/-! The two verification modes share a single finite program shape.
The certificate is supplied as a bit string, independent of the parsed
box. The only parameter of the parser interface is its finite code. -/
namespace Grid.FixedCheck
open FiniteProgram BudgetVerify
open FiniteProgram.Realized
variable {α : Type} [Data α]

abbrev RawBox := List ℕ × List Bool × List Bool
abbrev Bits := List Bool

def data (b : Box) : RawBox := (b.sides,b.budget,b.rows)

def verify (full : Bool) (x : RawBox × Bits) :=
  check full (x.1.1,x.1.2.1,x.1.2.2,x.2)

theorem verify_code (full : Bool) : Realized (verify full) :=
  (check_code full).comp (fst.left.pair (fst.right.left.pair (fst.right.right.pair snd)))

theorem parsed_membership (full : Bool) :
    ∃ p : Code (RawBox × Bits) Bool, p.safe ∧ ∃ K d : ℕ,
    (∀ y, (p.exec y).2 ≤ K*(width y+1)^d) ∧
    ∀ b : Box, b.yes full ↔ ∃ w : Bits,
      w.length ≤ b.rows.length * stride (volume b.h) ∧ (p.exec (data b,w)).1 = true := by
  obtain ⟨p,hp,K,d,h⟩ := (verify_code full).polynomial
  refine ⟨p,hp,K,d,fun y => (Nat.le_add_left _ _).trans (h y).2,fun b => ?_⟩
  have he (w : Bits) : (p.exec (data b,w)).1 = checker b full w :=
    (h _).1.trans (check_eq b full w)
  simp only [he]
  exact checker_correct b full

def decideRaw (row full : Bool) (o : Option RawBox) (w : Bits) :=
  match o with
  | none => false
  | some a => (row || decide (1 ≤ a.1.length)) && verify full (a,w)

def input (row : Bool) (x : Bits) := if row then readRow x else readRect x

def reader (row : Bool) (x : Bits) := (input row x).map data

def program (row full : Bool) (x : Bits × Bits) :=
  decideRaw row full (reader row x.1) x.2

theorem program_code (row full : Bool) (hr : Realized (reader row)) :
    Realized (program row full) := by
  let f (z : (Bits × Bits) × RawBox) :=
    (row || decide (1 ≤ z.2.1.length)) && verify full (z.2,z.1.2)
  have hf : Realized f := ((const row).or ((const 1).le snd.left.len)).and
    ((verify_code full).comp (snd.pair fst.right))
  apply ((hr.comp fst).casesOpt (const false) hf).congr
  intro x; unfold program decideRaw
  cases reader row x.1 <;> rfl

theorem row_eqv (full : Bool) (x w : Bits) :
    program true full (x,w) = (runRow full x w).1 := by
  rw [runRow_value]
  simp only [program,reader,input,if_true,verifyRow]
  cases readRow x with
  | none => rfl
  | some b => exact (check_eq b full w).trans (verifyParsed_value b full w).symm

theorem rect_eqv (full : Bool) (x w : Bits) :
    program false full (x,w) = (Languages.positiveVerifier full x w).1 := by
  simp only [program,reader,input,Bool.false_eq_true,if_false,Languages.positiveVerifier,
    Languages.positive,rectMeter_value,runRect_value,verifyRect]
  cases readRect x with
  | none => rfl
  | some b =>
    change (decide (1 ≤ b.sides.length) && check full (load b w)) =
      ((!b.sides.isEmpty) && (verifyParsed (some b) full w).1)
    rw [check_eq,verifyParsed_value]; cases b.sides <;> simp

end Grid.FixedCheck
