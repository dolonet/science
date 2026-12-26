import Grid.FiniteRange

/-! A smaller instruction set for the stack compiler. Counting,
indexing and the remaining arithmetic will be expanded into safe
loops before lowering a program. -/
namespace Grid.FiniteProgram

def Code.core : {α β : Type} → [Data α] → [Data β] → Code α β → Prop
  | _,_,_,_, @Code.pair _ _ _ _ _ _ p q
  | _,_,_,_, @Code.compose _ _ _ _ _ _ p q
  | _,_,_,_, @Code.applyOpt _ _ _ _ _ _ p q => p.core ∧ q.core
  | _,_,_,_, @Code.choose _ _ _ _ p q r => p.core ∧ q.core ∧ r.core
  | _,_,_,_, @Code.loop _ _ _ _ _ _ _ _ p => p.core
  | _,_,_,_, @Code.index _ _
  | _,_,_,_, @Code.length _ _
  | _,_,_,_, .readBit
  | _,_,_,_, .arithmetic .times
  | _,_,_,_, .arithmetic .quot
  | _,_,_,_, .arithmetic .rem => False
  | _,_,_,_, _ => True

def Core {α β : Type} [Data α] [Data β] (f : α → β) :=
  ∃ p : Code α β, p.safe ∧ p.core ∧ ∀ x, p.eval x = f x

end Grid.FiniteProgram
