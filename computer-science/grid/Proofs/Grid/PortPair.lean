import Grid.PortClock
import Grid.FiniteCoreLower

/-! Ordinary clocked transducers for a single bit string, or for a
pair of strings in a fixed self-delimiting representation. -/
namespace Grid.FiniteLower.Port
open ApproxRun GreedyRun.Control
open GreedyRun.Stacks (Op Trace State Machine)
variable {k : ℕ}

open FiniteProgram
abbrev Bits := List Bool

def paired (z : Bits × Bits) : Bits := (series (Bits × Bits)).input z

def leaf : List Symbol → Option (Bool × List Symbol)
  | .openTree :: .zero :: .closeTree :: xs => some (false,xs)
  | .openTree :: .one :: .closeTree :: xs => some (true,xs)
  | _ => none

def unroll : ℕ → List Symbol → Option (Bits × List Symbol)
  | _,.closeTree::xs => some ([],xs)
  | 0,_ => none
  | i+1,xs => do
    let (b,z) ← leaf xs
    let (l,v) ← unroll i z
    return (b::l,v)

theorem unroll_exact (xs : Bits) (ys : List Symbol) {n : ℕ} (h : xs.length ≤ n) :
    unroll n (sequenceBits xs ++ .closeTree::ys) = some (xs,ys) := by
  induction xs generalizing n with
  | nil => cases n <;> rfl
  | cons b xs ih =>
    cases n with
    | zero => simp at h
    | succ n =>
      have hh := ih (Nat.le_of_succ_le_succ h)
      have he : unroll (n+1) (sequenceBits (b::xs) ++ .closeTree::ys) =
          (unroll n (sequenceBits xs ++ .closeTree::ys)).bind
            (fun t => some (b :: t.1,t.2)) := by cases b <;> rfl
      rw [he,hh]
      rfl

theorem encoded_size (xs : Bits) : (encode (.seq .bit) xs).length = 3*xs.length+2 := by
  rw [encode,enclose_length]
  congr 1
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    rw [List.cons_bind,List.length_append,ih,List.length_cons]
    have he : (encode .bit b).length = 3 := rfl
    omega

theorem pair_size (x w : Bits) : (paired (x,w)).length = 6*x.length+6*w.length+12 := by
  change (encodeBits (encode (.pair (.seq .bit) (.seq .bit)) (x,w))).length = _
  rw [encodeBits_length,encode,enclose_length,List.length_append,encoded_size,encoded_size]
  omega


def recover (ys : Bits) : Option (Bits × Bits) := do
  let ts ← ofBits ys
  let (x,s) ← unroll ys.length (ts.drop 2)
  let (w,_) ← unroll ys.length s.tail
  return (x,w)

theorem pair_inverse (x w : Bits) : recover (paired (x,w)) = some (x,w) := by
  let n := (paired (x,w)).length
  have hn : n = 6*x.length + 6*w.length + 12 := pair_size x w
  have hx : x.length ≤ n := by omega
  have hw : w.length ≤ n := by omega
  have he : ofBits (paired (x,w)) =
      some (encode (.pair (.seq .bit) (.seq .bit)) (x,w)) := ofBits_encode _
  let s := Symbol.openTree :: (sequenceBits w ++ [.closeTree,.closeTree])
  have hd : (encode (.pair (.seq .bit) (.seq .bit)) (x,w)).drop 2 =
      sequenceBits x ++ .closeTree::s := by
    simp [encode,enclose,sequenceBits,s,List.append_assoc]
  unfold recover
  rw [he]
  simp only [Option.bind_eq_bind,Option.bind]
  rw [hd,unroll_exact _ _ hx]
  change ((unroll n (sequenceBits w ++ [.closeTree,.closeTree])).bind
    (fun z => some (x,z.1))) = _
  rw [unroll_exact w [Symbol.closeTree] hw]
  rfl

end Grid.FiniteLower.Port
