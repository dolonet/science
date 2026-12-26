import Grid.FiniteCoreDivision

/-! Elimination of the derived instructions preserves the function
on every argument, including invalid data and division by zero. No
preservation of the original meter is needed for polynomial time. -/
namespace Grid.FiniteProgram
variable {α β γ : Type} [Data α] [Data β] [Data γ]

theorem Code.toCore (p : Code α β) (hs : p.safe) : Core p.eval := by
  induction p with
  | pair p q hp hq => exact (hp hs.1).pair (hq hs.2)
  | compose q p hq hp => exact (hq hs.1).comp (hp hs.2)
  | choose p q r hp hq hr => exact (hp hs.1).branch (hq hs.2.1) (hr hs.2.2)
  | applyOpt p q hp hq =>
    obtain ⟨a,ha,ca,ea⟩ := hp hs.1
    obtain ⟨b,hb,cb,eb⟩ := hq hs.2
    refine ⟨.applyOpt a b,⟨ha,hb⟩,⟨ca,cb⟩,?_⟩
    rintro ⟨x,_|y⟩
    · exact eb x
    · exact ea (x,y)
  | loop k d p hp =>
    obtain ⟨a,ha,ca,ea⟩ := hp hs.1
    have e : a.eval = p.eval := funext ea
    refine ⟨.loop k d a,⟨ha,?_⟩,ca,fun x => congrArg (fun f => accumulate f x) e⟩
    rw [e]; exact hs.2
  | index => exact Core.index
  | length => exact Core.ident.len
  | readBit => exact Core.read_bit
  | arithmetic op =>
    cases op with
    | plus => exact Core.fst.add Core.snd
    | minus => exact Core.fst.sub Core.snd
    | times => exact Core.multiply
    | quot => exact Core.division_code.left
    | rem => exact Core.division_code.right
  | ident => exact Core.ident
  | literal b => exact Core.const b
  | fst => exact Core.fst
  | snd => exact Core.snd
  | wrap => exact Core.ident.wrap
  | uncons => exact ⟨.uncons,trivial,trivial,fun _ => rfl⟩
  | cons => exact ⟨.cons,trivial,trivial,fun _ => rfl⟩
  | digits => exact ⟨.digits,trivial,trivial,fun _ => rfl⟩
  | less => exact ⟨.less,trivial,trivial,fun _ => rfl⟩

theorem Realized.toCore {f : α → β} (h : Realized f) : Core f := by
  obtain ⟨p,hp,he⟩ := h
  exact (p.toCore hp).congr he

theorem Core.toRealized {f : α → β} (h : Core f) : Realized f := by
  obtain ⟨p,hp,_,he⟩ := h
  exact ⟨p,hp,he⟩

end Grid.FiniteProgram
