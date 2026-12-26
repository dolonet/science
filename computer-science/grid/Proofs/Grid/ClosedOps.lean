import Grid.ClosedInit

/-! Register macros assembled from the marker-controlled bit language.
The registers used for temporaries are fixed at assembly time. -/
namespace Grid.Closed
open Code CircuitRun
namespace Macro

def erase (i : Fin r) : Code r :=
  .repeatWhile (.not (.endmark (.work i))) (put i false ≫ₛ move (.work i) .right) ≫ₛ rewind (.work i)

def installBits (i : Fin r) : List Bool → Code r
  | [] => .skip
  | b::t => put i b ≫ₛ move (.work i) .right ≫ₛ installBits i t

def literalBits (j : ℕ) : List Bool := (List.range (binarySize j)).map j.testBit

def install (i : Fin r) (j : ℕ) : Code r := erase i ≫ₛ installBits i (literalBits j) ≫ₛ rewind (.work i)

def copyLimited (src dest : Fin r) : Code r := copy (.work src) dest

def addFrom (dst src scratch : Fin r) : Code r := copyLimited src scratch ≫ₛ addUsing dst scratch

def subFrom (dst src scratch : Fin r) : Code r := copyLimited src scratch ≫ₛ subUsing dst scratch

def setPred (dest : Fin r) (b : Bool) : Code r := put dest b

def ifPred (f : Fin r) (p q : Code r) : Code r := .branch (.bit (.work f)) p q

def whilePred (f : Fin r) (p : Code r) : Code r := .repeatWhile (.bit (.work f)) p

def le (dst a b t u : Fin r) : Code r :=
  copyLimited a t ≫ₛ copyLimited b u ≫ₛ subUsing t u ≫ₛ ifZero t (setPred dst true) (setPred dst false)

def eq (dst a b t u : Fin r) : Code r :=
  le dst a b t u ≫ₛ ifPred dst (le dst b a t u) .skip

def lt (dst a b t u : Fin r) : Code r :=
  le dst b a t u ≫ₛ ifPred dst (setPred dst false) (setPred dst true)

def whileBelow (cur stop flag t u : Fin r) (p : Code r) : Code r :=
  lt flag cur stop t u ≫ₛ whilePred flag (p ≫ₛ bumpFixed cur ≫ₛ lt flag cur stop t u)

def times (dst a b saved counter scratch : Fin r) : Code r :=
  copyLimited a saved ≫ₛ copyLimited b counter ≫ₛ erase dst ≫ₛ
    repeatPositive counter (addFrom dst saved scratch ≫ₛ decrement counter)

def quotient (q rem a b saved flag t u scratch : Fin r) : Code r :=
  copyLimited b saved ≫ₛ copyLimited a rem ≫ₛ erase q ≫ₛ
    ifZero saved .skip
      (le flag saved rem t u ≫ₛ whilePred flag
        (subFrom rem saved scratch ≫ₛ bumpFixed q ≫ₛ le flag saved rem t u))

def exponent (dst a b saved e keep counter scratch : Fin r) : Code r :=
  copyLimited a saved ≫ₛ copyLimited b e ≫ₛ install dst 1 ≫ₛ
    repeatPositive e (times dst dst saved keep counter scratch ≫ₛ decrement e)

def seekInputBy (src scratch : Fin r) : Code r :=
  rewind .input ≫ₛ copyLimited src scratch ≫ₛ repeatPositive scratch (move .input .right ≫ₛ decrement scratch)

/-- Copy the bootstrap's short canonical word into a cleared full slot. -/
def copyShort (src dest : Fin r) : Code r := erase dest ≫ₛ copy (.work src) dest

/-- A scratch tape of at least the maximum word width serves as a ruler.
Each visited counter bit marks exactly one position on that tape. -/
def ruler (src dest : Fin r) : Code r := erase dest ≫ₛ
  .repeatWhile (.not (.endmark (.work src))) (put dest true ≫ₛ move (.work dest) .right ≫ₛ move (.work src) .right) ≫ₛ
  rewind (.work src) ≫ₛ rewind (.work dest)

def prefixForward (src ruler : Fin r) : Code r :=
  .repeatWhile (.bit (.work ruler)) (move (.work src) .right ≫ₛ move (.work ruler) .right)

def prefixBackward (src ruler : Fin r) : Code r :=
  .repeatWhile (.not (.first (.work ruler))) (move (.work src) .left ≫ₛ move (.work ruler) .left ≫ₛ emitBit (.work src))

/-- The arithmetic tape is little endian; BookTape encodes each
fixed-width field from its most significant bit. -/
def prefixBy (src ruler : Fin r) : Code r := prefixForward src ruler ≫ₛ prefixBackward src ruler

end Macro
end Grid.Closed
