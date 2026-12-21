import ReadProgram

namespace Andreev.Bit

inductive Glyph
  | bit (b : Bool)
  | split
  | fixed (t : Token)
  | advance
  | fetch
  deriving DecidableEq

noncomputable instance : Fintype Glyph := Fintype.ofList
  ([.bit false, .bit true, .split, .advance, .fetch] ++
    (Finset.univ.toList.map Glyph.fixed)) (by
      intro a
      cases a with
      | bit b => cases b <;> simp
      | fixed t => simp
      | _ => simp)

abbrev Request := Token ⊕ ℕ

def requestCode : Request → List Glyph
  | .inl t => [.fixed t]
  | .inr j => List.replicate j .advance ++ [.fetch]

def inputStream (bits : List Bool) (qs : List Request) : List Glyph :=
  bits.reverse.map Glyph.bit ++ [.split] ++ qs.bind requestCode

def fetchToken (bits : List Bool) : Request → Token
  | .inl t => t
  | .inr j => if bits.get? j = some true then .inc else .nop

def inRange (bits : List Bool) (qs : List Request) : Prop :=
  ∀ j, Sum.inr j ∈ qs → j < bits.length

end Andreev.Bit
