import Grid.RouterFlat

/-! Uniform reductions in Section 7. A program reads the dimensions,
the payload length and one output address. It constructs the two output
dimensions, the output length and the code for the output bit. This
rules out any advice depending on the dimensions. -/
namespace Grid.Routing
open Grid.Complexity Grid.Complexity.Projection ThreeSAT Expr

def volume (P : Problem) (s : Shape) := Fintype.card (P.Port s)
def env (P : Problem) (s : Shape) (j : ℕ) : Input :=
  ⟨s.1,s.2,j,0,volume P s,0⟩

structure Layout (P : Problem) where
  address : ∀ s, P.Port s → ℕ
  inj : ∀ s, Function.Injective (address s)
  exactRange : ∀ s, Finset.univ.image (address s) = Finset.range (volume P s)

def block (d : ∀ s, Form s → Prop) : Layout (blockProblem d) where
  address := addr
  inj := addr_injective
  exactRange s := by
    have e : volume (blockProblem d) s = 6*s.2*s.1 :=
      Nat.add_left_cancel (formula_size s d)
    rw [e]; exact addr_exact s

def truth (d : ℕ → Finset (Finset Row.Point) → ℕ → Prop) :
    Layout (tableProblem d) where
  address := Table.address
  inj := Table.address_inj
  exactRange s := by
    have e : volume (tableProblem d) s = 2^s.1+s.2 :=
      Nat.add_left_cancel (table_size s d)
    rw [e]; exact Table.address_exact s

structure Program where
  first : Expr
  second : Expr
  length : Expr
  bit : Expr

variable {P Q : Problem}

def Realizes (A : Layout P) (B : Layout Q) (f : Copy P Q) (p : Program) :=
  ∀ s, (eval (env P s 0) p.first, eval (env P s 0) p.second) = f.reduction.shape s ∧
    eval (env P s 0) p.length = volume Q (f.reduction.shape s) ∧
    ∀ j, eval (env P s (B.address _ j)) p.bit =
      code (A.address s) (f.route s j)

theorem correct {A : Layout P} {B : Layout Q} {f : Copy P Q} {p : Program}
    (h : Realizes A B f p) (s : Shape) (x : P.Data s) (raw : ℕ → Bool)
    (hx : ∀ i, raw (A.address s i) = P.bits s x i) :
    (Q.yes _ (f.reduction.map s x) ↔ P.yes s x) ∧
    ∀ j, output p.bit (env P s (B.address _ j)) raw =
      Q.bits _ (f.reduction.map s x) j := by
  refine ⟨f.reduction.correct s x,fun j => ?_⟩
  rw [f.realizes,output,(h s).2.2]
  exact read_encoded _ _ _ hx _

def larger := sum (sum (.reg .m) (.reg .k)) (.lit 3)
def longer := sum (sum (.reg .m) (product (.lit 3) (.reg .k))) (.lit 4)
def gadget : Program := ⟨larger,longer,product (product (.lit 6) longer) larger,
  substitute (fun r => match r with
    | .index => .lit 0
    | r => .reg r) Clause.flat⟩

def tableLength := diff (.reg .index) (.reg .k)
def guard : Program :=
  ⟨sum (.reg .m) (.lit 2),.reg .k,sum (product (.lit 4) tableLength) (.reg .k),
  substitute (fun r => match r with
    | .m => tableLength
    | .index => .lit 0
    | r => .reg r) Table.program⟩

theorem uniform14 (mode : Option Mode) :
    Realizes (block _) (block _) (clauseCopy mode) gadget := by
  intro s
  refine ⟨rfl,?_,fun j => ?_⟩
  · have he : volume (membership mode) (expand s) =
        6*(expand s).2*(expand s).1 := Nat.add_left_cancel (formula_size (expand s) _)
    exact he.symm
  · apply Eq.trans _ (Clause.flat_eval s j)
    apply substitute_eval
    intro r
    cases r <;> rfl

theorem uniform15 (full : Bool) :
    Realizes (truth _) (truth _) (tableCopy full) guard := by
  intro s
  have h : volume minimum s = 2^s.1+s.2 := Nat.add_left_cancel (table_size s _)
  have he : volume (budget full) (enlarge s) =
        2^(s.1+2)+s.2 := Nat.add_left_cancel (table_size (enlarge s) _)
  refine ⟨rfl,?_,fun j => ?_⟩
  · change 4*(volume minimum s - s.2)+s.2 = volume (budget full) (enlarge s)
    rw [h,he,pow_add,Nat.add_sub_cancel,mul_comm]; rfl
  · apply Eq.trans _ (Table.correct s j)
    apply substitute_eval
    intro r
    cases r
    · change volume minimum s - s.2 = 2^s.1
      rw [h,Nat.add_sub_cancel]
    all_goals rfl

end Grid.Routing
