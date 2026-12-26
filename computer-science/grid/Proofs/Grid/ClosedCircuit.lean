import Grid.ClosedGraph
import Grid.WriterRunCircuitResult

/-! A closed polynomial-time machine tableau writer. Its finite program
computes one gate address and at most two predecessors at a time.
The local transition relation, boundary code, and polarity are static. -/
namespace Grid.Closed.Circuit
open Code Macro Print TimeCircuit CircuitRun Complexity.CookTableau Complexity.Stream
open Graph (Slot cp add sub mul div pow testEq testConst loop inc dec printer seq_closed loop_closed)

def setup (S coefficient degree : ℕ) : Graph.Program :=
  copyShort 0 1 ≫ₛ dec 1 ≫ₛ dec 1 ≫ₛ install 4 S ≫ₛ install 5 (slots S) ≫ₛ
  cp 46 1 ≫ₛ inc 46 ≫ₛ install 47 degree ≫ₛ pow 48 46 47 ≫ₛ install 47 coefficient ≫ₛ mul 2 47 48 ≫ₛ
  cp 3 2 ≫ₛ add 3 2 ≫ₛ add 3 1 ≫ₛ inc 3 ≫ₛ mul 6 4 5 ≫ₛ mul 7 3 6 ≫ₛ
  cp 46 2 ≫ₛ inc 46 ≫ₛ mul 8 46 7 ≫ₛ cp 9 8 ≫ₛ inc 9 ≫ₛ inc 9 ≫ₛ
  mul 10 3 4 ≫ₛ inc 10 ≫ₛ add 10 9 ≫ₛ cp 13 10 ≫ₛ dec 13 ≫ₛ
  cp 12 10 ≫ₛ inc 12 ≫ₛ inc 12 ≫ₛ cp 11 12 ≫ₛ inc 11 ≫ₛ install 15 1 ≫ₛ install 24 3

def bodyAddress (dst time point symbol flag : Slot) : Graph.Program :=
  mul dst time 7 ≫ₛ mul 46 point 6 ≫ₛ add dst 46 ≫ₛ mul 46 symbol 5 ≫ₛ add dst 46 ≫ₛ
    add dst flag ≫ₛ inc dst ≫ₛ inc dst

def fields (j a b : Slot) : Reg → Slot := Graph.fields j a b

def deliver (print : Bool) (tag : Tag) (f : Reg → Slot) : Graph.Program := Graph.deliver print tag f

def gate (emit polarity : Bool) (kind : Fin 4) : Graph.Program :=
  deliver emit (.gate (!polarity) kind) (fields 17 18 19)

def lastSlotWord (dst : Slot) : Graph.Program := cp dst 5 ≫ₛ dec dst

def bodyFields : Graph.Program :=
  cp 44 17 ≫ₛ dec 44 ≫ₛ dec 44 ≫ₛ div 25 45 44 7 ≫ₛ div 26 44 45 6 ≫ₛ div 27 28 44 5

def tripleFields : Graph.Program :=
  cp 44 28 ≫ₛ dec 44 ≫ₛ div 29 30 44 24 ≫ₛ mul 44 4 4 ≫ₛ div 31 45 29 44 ≫ₛ div 32 33 45 4

def previousRef (dst cell symbol : Slot) : Graph.Program :=
  cp 34 25 ≫ₛ dec 34 ≫ₛ lastSlotWord 35 ≫ₛ bodyAddress dst 34 cell symbol 35

def absentRef (dst symbol : Slot) (blank : ℕ) : Graph.Program :=
  testConst 40 symbol blank ≫ₛ ifPred 40 (install dst 1) (erase dst)

def leftRef (dst symbol : Slot) (blank : ℕ) : Graph.Program :=
  ifZero 26 (absentRef dst symbol blank) (cp 36 26 ≫ₛ dec 36 ≫ₛ previousRef dst 36 symbol)

def rightRef (dst symbol : Slot) (blank : ℕ) : Graph.Program :=
  cp 36 26 ≫ₛ inc 36 ≫ₛ testEq 40 36 3 ≫ₛ ifPred 40 (absentRef dst symbol blank) (previousRef dst 36 symbol)

def transitionSymbol {q a r : ℕ} {M : Complexity.CookTableau.Machine q a r} (D : Deterministic M) : Graph.Program :=
  commands ((List.finRange (triples (alphabetSize q a))).map (fun i =>
    let (a₀,b₀,c₀) := (tripleIndex (alphabetSize q a)).symm i
    let cell := cellIndex q a
    let next := (cell (D.localUpdate (cell.symm a₀) (cell.symm b₀) (cell.symm c₀))).val
    testConst 40 29 i.val ≫ₛ ifPred 40 (install 37 next) .skip))

def initialSymbol {q a r : ℕ} (M : Complexity.CookTableau.Machine q a r) (enc : Bool → Fin a) : Graph.Program :=
  let off := fun b => (cellIndex q a (b,none)).val
  let withHead := fun b => (cellIndex q a (b,some M.start)).val
  Macro.lt 40 26 2 93 94 ≫ₛ ifPred 40 (install 37 (off M.blank))
    (cp 36 26 ≫ₛ sub 36 2 ≫ₛ seekInputBy 36 89 ≫ₛ ifZero 36
      (.branch (.endmark .input) (install 37 (withHead M.blank))
        (.branch (.bit .input) (install 37 (withHead (enc true))) (install 37 (withHead (enc false)))))
      (.branch (.endmark .input) (install 37 (off M.blank))
        (.branch (.bit .input) (install 37 (off (enc true))) (install 37 (off (enc false))))) ≫ₛ rewind .input)

def bodyGate {q a r : ℕ} {M : Complexity.CookTableau.Machine q a r} (D : Deterministic M) (enc : Bool → Fin a) (emit polarity : Bool) : Graph.Program :=
  let blank := (cellIndex q a (offCell (M:=M))).val
  bodyFields ≫ₛ ifZero 25
    (initialSymbol M enc ≫ₛ testEq 40 37 27 ≫ₛ ifPred 40 (gate emit polarity 1) (gate emit polarity 0))
    (ifZero 28 (gate emit polarity 0) <|
      tripleFields ≫ₛ ifZero 30
        (leftRef 18 31 blank ≫ₛ previousRef 19 26 32 ≫ₛ gate emit polarity 2)
        (testEq 40 30 15 ≫ₛ ifPred 40
          (transitionSymbol D ≫ₛ testEq 40 37 27 ≫ₛ ifPred 40
            (cp 18 17 ≫ₛ dec 18 ≫ₛ rightRef 19 33 blank ≫ₛ gate emit polarity 2)
            (gate emit polarity 0))
          (cp 18 17 ≫ₛ dec 18 ≫ₛ dec 18 ≫ₛ dec 18 ≫ₛ cp 19 17 ≫ₛ dec 19 ≫ₛ gate emit polarity 3)))

def finalGate {q a r : ℕ} (M : Complexity.CookTableau.Machine q a r) (emit polarity : Bool) : Graph.Program :=
  cp 44 17 ≫ₛ sub 44 9 ≫ₛ ifZero 44 (gate emit polarity 0)
    (dec 44 ≫ₛ div 26 27 44 4 ≫ₛ cp 18 17 ≫ₛ dec 18 ≫ₛ erase 19 ≫ₛ
      commands ((List.finRange (alphabetSize q a)).map (fun i => if ((cellIndex q a).symm i).2 == some M.accept then
        testConst 40 27 i.val ≫ₛ ifPred 40 (lastSlotWord 35 ≫ₛ bodyAddress 19 2 26 27 35) .skip else .skip)) ≫ₛ
      gate emit polarity 3)

def atGate {q a r : ℕ} {M : Complexity.CookTableau.Machine q a r} (D : Deterministic M) (enc : Bool → Fin a) (emit polarity : Bool) : Graph.Program :=
  ifZero 17 (gate emit polarity 0) <|
    testEq 40 17 15 ≫ₛ ifPred 40 (gate emit polarity 1)
      (Macro.lt 40 17 9 93 94 ≫ₛ ifPred 40 (bodyGate D enc emit polarity) (finalGate M emit polarity))

def replay {q a r : ℕ} {M : Complexity.CookTableau.Machine q a r} (D : Deterministic M) (enc : Bool → Fin a) (emit polarity : Bool) : Graph.Program :=
  deliver emit .start (fields 14 14 14) ≫ₛ erase 16 ≫ₛ loop 16 12 23 (deliver emit .guard (fields 16 14 14)) ≫ₛ
  deliver emit (.finish (!polarity)) (fields 14 13 14) ≫ₛ erase 17 ≫ₛ loop 17 10 20 (atGate D enc emit polarity)

def body {q a r : ℕ} {L : List Bool → Prop} (P : PolynomialDecider (q:=q) (a:=a) (r:=r) L) (polarity : Bool) : Graph.Program :=
  setup (alphabetSize q a) P.coefficient P.degree ≫ₛ replay P.deterministic P.encode false polarity ≫ₛ
    cp 51 11 ≫ₛ add 51 50 ≫ₛ inc 51 ≫ₛ inc 51 ≫ₛ inc 51 ≫ₛ
    headerBits printer 51 50 11 52 53 23 93 94 ≫ₛ cp 52 51 ≫ₛ inc 52 ≫ₛ inc 52 ≫ₛ markWidth 52 56 ≫ₛ
    replay P.deterministic P.encode true polarity

def scale {q a r : ℕ} {L : List Bool → Prop} (P : PolynomialDecider (q:=q) (a:=a) (r:=r) L) : ℕ :=
  2*P.degree+2+binarySize (scaleConstant (alphabetSize q a) P.coefficient P.degree)+16

def program {q a r : ℕ} {L : List Bool → Prop} (P : PolynomialDecider (q:=q) (a:=a) (r:=r) L) (polarity : Bool) : Graph.Program :=
  withFrame 0 (scale P) (body P polarity)

end Grid.Closed.Circuit
