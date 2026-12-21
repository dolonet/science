import Init.Data.Fin.Lemmas

namespace DG285.Gates

inductive Color where
  | zero | one | two
  deriving DecidableEq

def bitColor : Bool → Color
  | false => .zero
  | true => .one

/-- The pinned anchor and the two edges to the third reference vertex. -/
def ReferencesPass (r0 r1 r2 : Color) : Prop :=
  r0 = .zero ∧ r1 = .one ∧ r0 ≠ r1 ∧ r2 ≠ r0 ∧ r2 ≠ r1

theorem references_pass_iff (r0 r1 r2 : Color) :
    ReferencesPass r0 r1 r2 ↔ r0 = .zero ∧ r1 = .one ∧ r2 = .two := by
  unfold ReferencesPass
  cases r0 <;> cases r1 <;> cases r2 <;> decide

theorem wire_colors (color : Color) :
    color ≠ .two ↔ ∃ bit : Bool, bitColor bit = color := by
  cases color with
  | zero => exact ⟨fun _ => ⟨false, rfl⟩, fun _ h => nomatch h⟩
  | one => exact ⟨fun _ => ⟨true, rfl⟩, fun _ h => nomatch h⟩
  | two =>
    exact ⟨fun h => False.elim (h rfl), fun ⟨bit, h⟩ => by cases bit <;> cases h⟩

theorem input_comparison (bit : Bool) : bitColor bit = .zero ↔ bit = false := by
  cases bit <;> decide

def nand (x y : Bool) : Bool := !(x && y)

/-- The four private vertices and the fresh output wire in the NAND diagram. -/
structure Gate where
  a : Color
  b : Color
  c : Color
  d : Color
  z : Bool
  deriving DecidableEq

/-- The vertex lists and the eight inequalities in the diagram.
The three wire vertices are bits, and the private vertex d has no list restriction. -/
def Gate.Passes (x y : Bool) (g : Gate) : Prop :=
  g.a ≠ .two ∧ g.b ≠ .zero ∧ g.c ≠ .one ∧
  bitColor y ≠ g.c ∧ g.c ≠ g.b ∧ g.b ≠ bitColor y ∧
  g.b ≠ g.a ∧ g.a ≠ g.d ∧ g.d ≠ g.b ∧
  bitColor g.z ≠ g.a ∧ g.d ≠ bitColor x

def Gate.extension (x y : Bool) : Gate :=
  if y then ⟨bitColor x, .two, .zero, bitColor (!x), nand x y⟩
  else ⟨.zero, .one, .two, .two, nand x y⟩

instance (x y : Bool) (g : Gate) : Decidable (g.Passes x y) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))

theorem Gate.passes_iff (x y : Bool) (g : Gate) :
    g.Passes x y ↔ g = Gate.extension x y := by
  cases g with
  | mk a b c d z =>
    cases x <;> cases y <;> cases a <;> cases b <;> cases c <;>
      cases d <;> cases z <;> decide

theorem Gate.extension_output (x y : Bool) : (Gate.extension x y).z = nand x y := by
  cases y <;> rfl

theorem Gate.and_inside (x y : Bool) (g : Gate) (h : g.Passes x y) :
    g.a = bitColor (x && y) := by
  have hg := (Gate.passes_iff x y g).1 h
  cases hg
  cases x <;> cases y <;> rfl

theorem Gate.unique_extension (x y : Bool) :
    ∃ g : Gate, g.Passes x y ∧ g.z = nand x y ∧
      ∀ h : Gate, h.Passes x y → h = g :=
  ⟨Gate.extension x y, (Gate.passes_iff x y _).2 rfl,
    Gate.extension_output x y, fun h => (Gate.passes_iff x y h).1⟩

/-- A topological list of steps. A step appends one wire. Both arguments
can be any earlier wire, including two occurrences of the same wire. -/
inductive Circuit (k : Nat) : Nat → Type where
  | inputs : Circuit k k
  | constant : Circuit k n → Bool → Circuit k (n + 1)
  | nandGate : Circuit k n → Fin n → Fin n → Circuit k (n + 1)

namespace Circuit

/-- The previous wire indices embed via `Fin.castSucc`; the last index is fresh. -/
private def appendWire (bit : Bool) (previous : Fin n → Bool) : Fin (n + 1) → Bool :=
  Fin.lastCases bit previous

/-- One bit per input or constant and one gate tuple per NAND step.
Each wire has a single color shared by all its uses. -/
def Labels : {n : Nat} → Circuit k n → Type
  | _, .inputs => Fin k → Bool
  | _, .constant c _ => c.Labels × Bool
  | _, .nandGate c _ _ => c.Labels × Gate

def wire : {n : Nat} → (c : Circuit k n) → c.Labels → Fin n → Bool
  | _, .inputs, l => l
  | _, .constant c _, l => appendWire l.2 (wire c l.1)
  | _, .nandGate c _ _, l => appendWire l.2.z (wire c l.1)

/-- Read the original input wires by their comparisons to reference zero. -/
def readInputs : {n : Nat} → (c : Circuit k n) → c.Labels → Fin k → Bool
  | _, .inputs, l => l
  | _, .constant c _, l => readInputs c l.1
  | _, .nandGate c _ _, l => readInputs c l.1

def eval (input : Fin k → Bool) : {n : Nat} → Circuit k n → Fin n → Bool
  | _, .inputs => input
  | _, .constant c b => appendWire b (eval input c)
  | _, .nandGate c x y => appendWire (nand (eval input c x) (eval input c y)) (eval input c)

/-- Local constraints with the input read against reference zero.
A constant's equality to its reference becomes equality of bits. -/
def Passes (input : Fin k → Bool) : {n : Nat} → (c : Circuit k n) → c.Labels → Prop
  | _, .inputs, l => l = input
  | _, .constant c b, l => Passes input c l.1 ∧ l.2 = b
  | _, .nandGate c x y, l => Passes input c l.1 ∧ l.2.Passes (wire c l.1 x) (wire c l.1 y)

def extension (input : Fin k → Bool) : {n : Nat} → (c : Circuit k n) → c.Labels
  | _, .inputs => input
  | _, .constant c b => (extension input c, b)
  | _, .nandGate c x y =>
    let l := extension input c
    (l, Gate.extension (wire c l x) (wire c l y))

theorem passes_iff (input : Fin k → Bool) (c : Circuit k n) (l : c.Labels) :
    Passes input c l ↔ l = extension input c := by
  induction c with
  | inputs => rfl
  | constant c b ih =>
    rcases l with ⟨previous, bit⟩
    change (Passes input c previous ∧ bit = b) ↔
      (previous, bit) = (extension input c, b)
    constructor
    · intro ⟨hp, hb⟩
      have h := (ih previous).1 hp
      cases h
      cases hb
      rfl
    · intro h
      cases h
      exact ⟨(ih _).2 rfl, rfl⟩
  | nandGate c x y ih =>
    rcases l with ⟨previous, gate⟩
    change (Passes input c previous ∧ gate.Passes (wire c previous x) (wire c previous y)) ↔
      (previous, gate) = (extension input c,
        Gate.extension (wire c (extension input c) x) (wire c (extension input c) y))
    constructor
    · intro ⟨hp, hg⟩
      have h := (ih previous).1 hp
      cases h
      have h := (Gate.passes_iff _ _ gate).1 hg
      cases h
      rfl
    · intro h
      cases h
      exact ⟨(ih _).2 rfl, (Gate.passes_iff _ _ _).2 rfl⟩

theorem wire_extension (input : Fin k → Bool) (c : Circuit k n) :
    wire c (extension input c) = eval input c := by
  induction c with
  | inputs => rfl
  | constant c b ih =>
    change appendWire b (wire c (extension input c)) = appendWire b (eval input c)
    rw [ih]
  | nandGate c x y ih =>
    change appendWire (Gate.extension (wire c (extension input c) x)
      (wire c (extension input c) y)).z (wire c (extension input c)) =
      appendWire (nand (eval input c x) (eval input c y)) (eval input c)
    rw [Gate.extension_output, ih]

theorem readInputs_extension (input : Fin k → Bool) (c : Circuit k n) :
    readInputs c (extension input c) = input := by
  induction c with
  | inputs => rfl
  | constant _ _ ih => exact ih
  | nandGate _ _ _ ih => exact ih

/-- Passing all comparisons, including the output's comparison with reference one. -/
def Accepts (input : Fin k → Bool) (c : Circuit k n) (out : Fin n) (l : c.Labels) : Prop :=
  Passes input c l ∧ wire c l out = true

theorem accepts_iff (input : Fin k → Bool) (c : Circuit k n) (out : Fin n) (l : c.Labels) :
    Accepts input c out l ↔ eval input c out = true ∧ l = extension input c := by
  constructor
  · intro ⟨hp, ho⟩
    have hl := (passes_iff input c l).1 hp
    rw [hl, wire_extension] at ho
    exact ⟨ho, hl⟩
  · intro ⟨ho, hl⟩
    exact ⟨(passes_iff input c l).2 hl, by rw [hl, wire_extension]; exact ho⟩

theorem accepting_iff_unique_labeling (input : Fin k → Bool) (c : Circuit k n) (out : Fin n) :
    eval input c out = true ↔
      ∃ l : c.Labels, Accepts input c out l ∧
        ∀ other : c.Labels, Accepts input c out other → other = l := by
  constructor
  · intro h
    exact ⟨extension input c, (accepts_iff input c out _).2 ⟨h, rfl⟩,
      fun other ho => ((accepts_iff input c out other).1 ho).2⟩
  · intro ⟨l, hl, _⟩
    exact ((accepts_iff input c out l).1 hl).1

/-- The other inverse: extending the input read from a passing labeling
recovers that labeling, and the read input evaluates to true. -/
theorem accepted_labeling_recovers (c : Circuit k n) (out : Fin n) (l : c.Labels)
    (h : Accepts (readInputs c l) c out l) :
    eval (readInputs c l) c out = true ∧ extension (readInputs c l) c = l :=
  let ⟨evaluatesTrue, eqExtension⟩ := (accepts_iff (readInputs c l) c out l).1 h
  ⟨evaluatesTrue, eqExtension.symm⟩

end Circuit

#print axioms references_pass_iff
#print axioms wire_colors
#print axioms input_comparison
#print axioms Gate.unique_extension
#print axioms Gate.and_inside
#print axioms Circuit.passes_iff
#print axioms Circuit.wire_extension
#print axioms Circuit.readInputs_extension
#print axioms Circuit.accepting_iff_unique_labeling
#print axioms Circuit.accepted_labeling_recovers

end DG285.Gates
