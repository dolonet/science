import Grid.TrackGraphProgram

/-! A finite nondeterministic instruction table for witness requests.
A request makes one of three choices (zero, one, or end). Ordinary
arithmetic subroutines are assembled with the existing Closed compiler. -/
namespace Grid.Register.RSpace.Choice
open Closed

inductive Instruction (r : ℕ)
  | local (op : Closed.Instruction r)
  | request (zero one eof : ℕ)

abbrev Table (r : ℕ) := List (Instruction r)

def destination (zero one eof : ℕ) (j : Fin 3) : ℕ :=
  match j.val with | 0 => zero | 1 => one | _ => eof

def Instruction.checked (n : ℕ) (rd : Head r → Symbol) (j : Fin 3) :
    Instruction r → Option (LocalCommand r n)
  | .local p => p.checked n rd
  | .request zero one eof =>
    let next := destination zero one eof j
    if h : next < n then some ⟨⟨next,h⟩,.stay,none⟩ else none

def program (m : Table r) (accept : Finset (Fin (m.length+2))) : TrackGraph.Program r (m.length+2) 3 :=
  ⟨⟨0,by omega⟩,accept,fun q rd j => (m.get? q.val).bind (Instruction.checked _ rd j)⟩

inductive Script (r : ℕ)
  | deterministic (p : Code r)
  | request (zero one eof : Script r)
  | seq (p q : Script r)
  | branch (test : Test r) (yes no : Script r)
  | repeatWhile (test : Test r) (body : Script r)

namespace Script

def length : Script r → ℕ
  | .deterministic p => p.length
  | .request p q z => 1+p.length+q.length+z.length
  | .seq p q => p.length+q.length
  | .branch _ p q => 1+p.length+q.length
  | .repeatWhile _ p => 1+p.length

def entry (p : Script r) (first stop : ℕ) : ℕ := if p.length = 0 then stop else first

def assemble : Script r → ℕ → ℕ → Table r
  | .deterministic p,f,z => (p.assemble f z).map Instruction.local
  | .request p q a,f,z =>
    let i := f+1
    let j := i+p.length
    let k := j+q.length
    Instruction.request (p.entry i z) (q.entry j z) (a.entry k z) ::
      (p.assemble i z ++ q.assemble j z ++ a.assemble k z)
  | .seq p q,f,z => p.assemble f (q.entry (f+p.length) z) ++ q.assemble (f+p.length) z
  | .branch b p q,f,z =>
    Instruction.local (.jumpIf b (p.entry (f+1) z) (q.entry (f+1+p.length) z)) ::
      (p.assemble (f+1) z ++ q.assemble (f+1+p.length) z)
  | .repeatWhile b p,f,z =>
    Instruction.local (.jumpIf b (p.entry (f+1) f) z) :: p.assemble (f+1) f

@[simp] theorem assemble_length (p : Script r) (f z : ℕ) : (p.assemble f z).length = p.length := by
  induction p generalizing f z <;> simp [assemble,length, *,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

def compile (p : Script r) : Table r := p.assemble 0 p.length

def noExtend : Script r → Bool
  | .deterministic p => p.noExtend
  | .request p q a => p.noExtend && q.noExtend && a.noExtend
  | .seq p q | .branch _ p q => p.noExtend && q.noExtend
  | .repeatWhile _ p => p.noExtend

end Script

inductive Eval : Script r → Closed.Store r → List Bool → Closed.Store r → List Bool → Prop
  | det {p s t w out} : Code.Eval p s out t → Eval (.deterministic p) s w t w
  | zero {p q z s t x w} : Eval p s x t w → Eval (.request p q z) s (false::x) t w
  | one {p q z s t x w} : Eval q s x t w → Eval (.request p q z) s (true::x) t w
  | eof {p q z s t w} : Eval z s [] t w → Eval (.request p q z) s [] t w
  | seq {p q s t u x y z} : Eval p s x t y → Eval q t y u z → Eval (.seq p q) s x u z
  | yes {b p q s t x y} : b.eval s = true → Eval p s x t y → Eval (.branch b p q) s x t y
  | no {b p q s t x y} : b.eval s = false → Eval q s x t y → Eval (.branch b p q) s x t y
  | stop {b p s x} : b.eval s = false → Eval (.repeatWhile b p) s x s x
  | again {b p s t u x y z} : b.eval s = true → Eval p s x t y →
      Eval (.repeatWhile b p) t y u z → Eval (.repeatWhile b p) s x u z

theorem Eval.suffix {p : Script r} {s t x y} (h : Eval p s x t y) :
    ∃ used : List Bool, x = used++y := by
  induction h with
  | det | stop => exact ⟨[],rfl⟩
  | zero _ ih => obtain ⟨a,ha⟩ := ih; exact ⟨false::a,congrArg (false::·) ha⟩
  | one _ ih => obtain ⟨a,ha⟩ := ih; exact ⟨true::a,congrArg (true::·) ha⟩
  | eof _ ih => exact ih
  | seq _ _ h g | again _ _ _ h g =>
    obtain ⟨a,ha⟩ := h
    obtain ⟨b,hb⟩ := g
    exact ⟨a++b,by rw [ha,hb,List.append_assoc]⟩
  | yes _ _ h | no _ _ h => exact h

end Grid.Register.RSpace.Choice
