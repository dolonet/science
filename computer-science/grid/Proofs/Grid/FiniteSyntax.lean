import Grid.FiniteData
import Grid.BudgetVerifyCodec

/-! First-order programs on finite products and lists of bit strings.
Each loop traverses its input list once. Its state can gain at most
a fixed polynomial in the context and the item at one iteration.
The certificate is erased, and neither its proof nor a Lean closure
is an executable instruction. -/
namespace Grid.FiniteProgram
variable {α β γ δ : Type} [Data α] [Data β] [Data γ] [Data δ]

inductive Op
  | plus | times | minus | quot | rem
  deriving DecidableEq

def Op.act : Op → ℕ → ℕ → ℕ
  | .plus => (· + ·)
  | .times => (· * ·)
  | .minus => (· - ·)
  | .quot => (· / ·)
  | .rem => (· % ·)

def accumulate (step : (α × β × γ) → γ) (p : α × List β × γ) :=
  p.2.1.foldl (fun u item => step (p.1,item,u)) p.2.2

def Increments (step : (α × β × γ) → γ) (K d : ℕ) :=
  ∀ c x s, width (step (c,x,s)) ≤ width s + K*(width c + width x + 1)^d

inductive Code : (D E : Type) → [Data D] → [Data E] → Type 1
  | ident {α : Type} [Data α] : Code α α
  | literal {α β : Type} [Data α] [Data β] (v : β) : Code α β
  | fst {α β : Type} [Data α] [Data β] : Code (α × β) α
  | snd {α β : Type} [Data α] [Data β] : Code (α × β) β
  | pair {α β γ : Type} [Data α] [Data β] [Data γ] :
    Code α β → Code α γ → Code α (β × γ)
  | compose {α β γ : Type} [Data α] [Data β] [Data γ] :
    Code β γ → Code α β → Code α γ
  | choose {α β : Type} [Data α] [Data β] :
    Code α Bool → Code α β → Code α β → Code α β
  | applyOpt {α β γ : Type} [Data α] [Data β] [Data γ] :
    Code (α × β) γ → Code α γ → Code (α × Option β) γ
  | wrap {α : Type} [Data α] : Code α (Option α)
  | uncons {α : Type} [Data α] : Code (List α) (Option (α × List α))
  | cons {α : Type} [Data α] : Code (α × List α) (List α)
  | index {α : Type} [Data α] : Code (List α × ℕ) (Option α)
  | length {α : Type} [Data α] : Code (List α) ℕ
  | digits : Code ℕ (List Bool)
  | less : Code (ℕ × ℕ) Bool
  | readBit : Code (ℕ × ℕ) Bool
  | arithmetic (op : Op) : Code (ℕ × ℕ) ℕ
  | loop {α β γ : Type} [Data α] [Data β] [Data γ] (K d : ℕ) :
    Code (α × β × γ) γ → Code (α × List β × γ) γ

def Code.eval : {α β : Type} → [Data α] → [Data β] → Code α β → α → β
  | _,_,_,_, @Code.ident _ _, x => x
  | _,_,_,_, @Code.literal _ _ _ _ b, _ => b
  | _,_,_,_, @Code.fst _ _ _ _, x => x.1
  | _,_,_,_, @Code.snd _ _ _ _, x => x.2
  | _,_,_,_, @Code.pair _ _ _ _ _ _ p q, x => (p.eval x,q.eval x)
  | _,_,_,_, @Code.compose _ _ _ _ _ _ q p, x => q.eval (p.eval x)
  | _,_,_,_, @Code.choose _ _ _ _ p q r, x => if p.eval x then q.eval x else r.eval x
  | _,_,_,_, @Code.applyOpt _ _ _ _ _ _ p q, x =>
    match x.2 with | none => q.eval x.1 | some y => p.eval (x.1,y)
  | _,_,_,_, @Code.wrap _ _, x => some x
  | _,_,_,_, @Code.uncons _ _, x => match x with | [] => none | a::t => some (a,t)
  | _,_,_,_, @Code.cons _ _, x => x.1::x.2
  | _,_,_,_, @Code.index _ _, x => x.1.get? x.2
  | _,_,_,_, @Code.length _ _, x => x.length
  | _,_,_,_, .digits, n => BudgetVerify.checkedDigits n
  | _,_,_,_, .less, x => decide (x.1 ≤ x.2)
  | _,_,_,_, .readBit, x => x.1.testBit x.2
  | _,_,_,_, .arithmetic op, x => op.act x.1 x.2
  | _,_,_,_, @Code.loop _ _ _ _ _ _ _ _ p, x => accumulate p.eval x

def Code.safe : {α β : Type} → [Data α] → [Data β] → Code α β → Prop
  | _,_,_,_, @Code.pair _ _ _ _ _ _ p q
  | _,_,_,_, @Code.compose _ _ _ _ _ _ p q
  | _,_,_,_, @Code.applyOpt _ _ _ _ _ _ p q => p.safe ∧ q.safe
  | _,_,_,_, @Code.choose _ _ _ _ p q r => p.safe ∧ q.safe ∧ r.safe
  | _,_,_,_, @Code.loop _ _ _ a b c K d p => p.safe ∧ @Increments _ _ _ a b c p.eval K d
  | _,_,_,_, _ => True

def Realized (f : α → β) := ∃ p : Code α β, p.safe ∧ ∀ x, p.eval x = f x

end Grid.FiniteProgram
