import Grid.PortPair

/-! Composition with the read and write routines, parameterized by the
compiler for finite programs. No length information is passed in. -/
namespace Grid.FiniteLower.Port
open FiniteProgram ApproxRun

def Compiler : Prop := ∀ {α β : Type} [Data α] [Data β] {f : α → β},
    Realized f → Nonempty (Implementation f)

theorem strings (compiler : Compiler) {f : Bits → Bits} (h : Realized f) :
    Computes id f := by
  obtain ⟨p⟩ := compiler h
  have he : (fun x => transmit true (f x)) = f := funext (fun x => plain_bits _)
  have hc := ordinary raw p true
  rw [he] at hc
  exact hc

theorem predicate (compiler : Compiler) {f : Bits × Bits → Bool} (h : Realized f) :
    Computes paired (fun z => [f z]) := by
  obtain ⟨p⟩ := compiler h
  have he (y : Bool) : transmit true y = [y] := by cases y <;> rfl
  have hc := ordinary (series (Bits × Bits)) p true
  simp only [he] at hc
  exact hc

def status : Option Bits → Bits
  | none => [false]
  | some x => true :: x

theorem reported (compiler : Compiler) {f : Bits → Option Bits} (h : Realized f) :
    Computes id (fun x => status (f x)) := by
  apply strings compiler
  apply (h.casesOpt (Realized.const [false])
    ((Realized.const true).cons Realized.snd)).congr
  intro x; cases f x <;> rfl

end Grid.FiniteLower.Port
