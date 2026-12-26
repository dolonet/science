import Grid.FiniteCoreLower
import Grid.FiniteLowerArithmetic
import Grid.FiniteLowerDigits
import Grid.FiniteLowerFoldMachine

/-! Compile each safe finite first-order program to a finite stack
controller. Derived numeric instructions are eliminated first. -/
namespace Grid.FiniteLower
open FiniteProgram
variable {α β : Type} [Data α] [Data β]

theorem compile (p : Code α β) (hs : p.safe) (hc : p.core) : Nonempty (Implementation p.eval) := by
  induction p with
  | ident => exact ⟨Implementation.ident⟩
  | literal value => exact ⟨Implementation.constant value⟩
  | fst => exact ⟨Implementation.left⟩
  | snd => exact ⟨Implementation.right⟩
  | pair p q hp hq =>
    obtain ⟨P⟩ := hp hs.1 hc.1
    obtain ⟨Q⟩ := hq hs.2 hc.2
    exact P.pair Q
  | compose q p hq hp =>
    obtain ⟨P⟩ := hp hs.2 hc.2
    obtain ⟨Q⟩ := hq hs.1 hc.1
    exact ⟨P.sequence Q⟩
  | choose p q r hp hq hr =>
    obtain ⟨P⟩ := hp hs.1 hc.1
    obtain ⟨Q⟩ := hq hs.2.1 hc.2.1
    obtain ⟨R⟩ := hr hs.2.2 hc.2.2
    exact P.choose Q R
  | applyOpt p q hp hq =>
    obtain ⟨P⟩ := hp hs.1 hc.1
    obtain ⟨Q⟩ := hq hs.2 hc.2
    exact P.applyOptional Q
  | wrap => exact ⟨Implementation.optional⟩
  | uncons => exact ⟨Implementation.uncons⟩
  | cons => exact ⟨Implementation.cons⟩
  | index => cases hc
  | length => cases hc
  | digits => exact ⟨Implementation.digits⟩
  | less => exact ⟨arithmetic.less⟩
  | readBit => cases hc
  | arithmetic op =>
    cases op with
    | plus => exact ⟨arithmetic.plus⟩
    | times => cases hc
    | minus => exact ⟨arithmetic.minus⟩
    | quot => cases hc
    | rem => cases hc
  | loop k d p hp =>
    obtain ⟨P⟩ := hp hs.1 hc
    exact P.fold hs.2

theorem implement {f : α → β} (h : Realized f) : Nonempty (Implementation f) := by
  obtain ⟨p,hp,hc,he⟩ := h.toCore
  obtain ⟨P⟩ := compile p hp hc
  exact ⟨P.congr he⟩

end Grid.FiniteLower
