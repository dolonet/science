import Grid.FiniteBasic

/-! An interpreter returning the value together with a size-sensitive
charge. Both reads and copies of registers are charged. Multiplication,
division and bit addressing have a cubic allowance in the binary
lengths of their operands. -/
namespace Grid.FiniteProgram
variable {α β γ δ : Type} [Data α] [Data β] [Data γ] [Data δ]


def rate (n : ℕ) := (n+1)^3

def finish (x : α) (y : β) (z : ℕ) : β × ℕ := (y,z + rate (width x + width y))

def advance (q : (α × β × γ) → γ × ℕ) (x : α) (s : γ × ℕ) (v : β) : γ × ℕ :=
  let t := q (x,v,s.1)
  (t.1,s.2+t.2+1)

def Code.exec : {α β : Type} → [Data α] → [Data β] → Code α β → α → β × ℕ
  | _,_,_,_, @Code.pair _ _ _ a b c p q, x =>
    let u := p.exec x
    let v := q.exec x
    @finish _ _ a (.pair b c) x (u.1,v.1) (u.2+v.2)
  | _,_,_,_, @Code.compose _ _ _ a _ c q p, x =>
    let u := p.exec x
    let v := q.exec u.1
    @finish _ _ a c x v.1 (u.2+v.2)
  | _,_,_,_, @Code.choose _ _ a b p q r, x =>
    let u := p.exec x
    let v := if u.1 then q.exec x else r.exec x
    @finish _ _ a b x v.1 (u.2+v.2)
  | _,_,_,_, @Code.applyOpt _ _ _ a b c p q, x =>
    let u := match x.2 with | none => q.exec x.1 | some y => p.exec (x.1,y)
    @finish _ _ (.pair a (.opt b)) c x u.1 u.2
  | _,_,_,_, @Code.loop _ _ _ a b c _ _ p, x =>
    let t := x.2.1.foldl (advance p.exec x.1) (x.2.2,0)
    @finish _ _ (.pair a (.pair (.seq b) c)) c x t.1 t.2
  | _,_,_,_, @Code.ident _ a,x => @finish _ _ a a x x 0
  | _,_,_,_, @Code.literal _ _ a b v,x => @finish _ _ a b x v 0
  | _,_,_,_, @Code.fst _ _ a b,x => @finish _ _ (.pair a b) a x x.1 0
  | _,_,_,_, @Code.snd _ _ a b,x => @finish _ _ (.pair a b) b x x.2 0
  | _,_,_,_, @Code.wrap _ a,x => @finish _ _ a (.opt a) x (some x) 0
  | _,_,_,_, @Code.uncons _ a,x => @finish _ _ (.seq a) (.opt (.pair a (.seq a))) x
    ((@Code.uncons _ a).eval x) 0
  | _,_,_,_, @Code.cons _ a,x => @finish _ _ (.pair a (.seq a)) (.seq a) x (x.1::x.2) 0
  | _,_,_,_, @Code.index _ a,x => @finish _ _ (.pair (.seq a) .num) (.opt a) x (x.1.get? x.2) 0
  | _,_,_,_, @Code.length _ a,x => @finish _ _ (.seq a) .num x x.length 0
  | _,_,_,_, .digits,x => finish x (BudgetVerify.checkedDigits x) 0
  | _,_,_,_, .less,x => finish x (decide (x.1 ≤ x.2)) 0
  | _,_,_,_, .readBit,x => finish x (x.1.testBit x.2) 0
  | _,_,_,_, .arithmetic o,x => finish x (o.act x.1 x.2) 0

theorem advance_value (q : (α × β × γ) → γ × ℕ) (p : α × β × γ → γ)
    (h : ∀ x, (q x).1 = p x) (c : α) (l : List β) (u : γ × ℕ) :
    (l.foldl (advance q c) u).1 = l.foldl (fun s i => p (c,i,s)) u.1 := by
  induction l generalizing u with
  | nil => rfl
  | cons a t ih => rw [List.foldl_cons,List.foldl_cons,ih]; simp only [advance,h]

theorem Code.exec_value {p : Code α β} (x : α) : (p.exec x).1 = p.eval x := by
  induction p with
  | pair p q hp hq => simp only [Code.exec,Code.eval,finish,hp,hq]
  | compose q p hq hp => simp only [Code.exec,Code.eval,finish,hp,hq]
  | choose p q r hp hq hr =>
    simp only [Code.exec,Code.eval,finish,hp]
    split <;> first | exact hq _ | exact hr _
  | applyOpt p q hp hq =>
    rcases x with ⟨x,_|y⟩
    · exact hq _
    · exact hp _
  | loop _ _ p hp => exact advance_value p.exec p.eval hp x.1 x.2.1 (x.2.2,0)
  | _ => rfl

end Grid.FiniteProgram
