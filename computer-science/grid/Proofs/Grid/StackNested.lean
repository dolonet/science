import Grid.DispatchTheorem

/-! All nested geometric plans use the same evaluator with the
plain engine. They contain no requests. The bound covers every step
of every invocation, including the final return. -/
namespace Grid.Physical.Dispatch
open Finset Succinct SuccinctCost Scan
open ScanDigits (SignedRow signedSum)
variable {d B : ℕ} {n : Fin d → ℤ}
variable {X : Finset (Point (Fin d))} {l : List (Raw (Fin d) B)}
variable {D : Tape X l} {k i j : ℕ}
variable {E : Tape (screen n) l}
variable {b : Engine}
variable {F : Book D}
open Wire

def inner (P : Port F) (q : Plan X B i) (j : ℕ) :=
  drive (operation P .plain) (lower l q) j (.enter [],[])

def steps (M i : ℕ) := 2*(M+4)^i

def check (P : Port F) (q : Plan X B i) :=
  output (inner P q (steps P.bits.length i)).1

theorem inner_run (P : Port F) (q : Plan X B i) :
    check P q = answer P q ∧ ∀ t,
      (pack (inner P q t).1).length ≤ (i+1)*(4*P.bits.length+7).size := by
  have hh : B ≤ P.bits.length := P.valid.symm ▸ BookTape.bookTape_bound F
  have h := (lower_cost (l:=l) q).2.trans (live_le q)
  have he := (weight_bound _ h).trans (Nat.pow_le_pow_left (Nat.add_le_add_right hh _) _)
  obtain ⟨hu,hd⟩ := machine (operation P .plain) _ _ _ h he []
  refine ⟨?_,fun t => ?_⟩
  · rw [check,inner,steps,hu,lower_eval]
    rfl
  · rw [(pack_spec _).1]
    exact Nat.mul_le_mul (Nat.succ_le_succ (hd t)) (Nat.size_le_size (by omega))

def localCount (P : Port F) (r : State X l) (f : Family) (j : ℕ) :=
  if h : j < X.card then check P (live P r f ⟨j,h⟩) else false

def localMachine (P : Port F) (r : State X l) (f : Family) : IndexedWalkChecks X where
  startOK i := check P (live P r f (low (X:=X) i))
  edgeOK i j := check P (transition P r f i j)
  emptyOK := check P (choose P r f emptyQuery)
  fuel := ⟨2 * min X.card (tally (localCount P r f) 0 X.card),by omega⟩
  flip := toggle (X:=X)

theorem localMachine_eq (P : Port F) (r : State X l) (f : Family) :
    localMachine P r f = Wire.path P r f := by
  have he : localCount P r f = counts P r f := by
    funext j
    simp only [localCount,counts,(inner_run P _).1]
  simp only [localMachine,Wire.path,he,(inner_run P _).1]

def pass (P : Port F) (r : State X l) (f : Family) (kind : SignedHorn.Kind) :
    ℕ → Vec X
  | 0 => fill (fun _ => false)
  | m+1 =>
    let v := pass P r f kind m
    fill (fun j => check P (Wire.change P r f kind v j))

theorem pass_eq (P : Port F) (r : State X l) (f : Family) (kind : SignedHorn.Kind) (m : ℕ) :
    pass P r f kind m = fillRounds P r f kind m := by
  induction m with
  | zero => rfl
  | succ _ ih => simp only [pass,fillRounds,ih,(inner_run P _).1]

def propTest (P : Port F) (r : State X l) (f : Family) (kind : SignedHorn.Kind) :=
  let v := pass P r f kind ((localMachine P r f).fuel.val / 2)
  check P (cleanTest P r f (lastRound P r f v kind))

def imageTest (P : Port F) (r : State X l) (f : Family) : ReaderStep Bool :=
  fun s =>
    let t := s.take X.card
    let v := fun j : Fin X.card => (t.get? j.val).getD false
    (check P (cleanTest P r f (i:=17) (fun u x => invert (!u) (shade P r f v x))),s.drop X.card)

def nested (P : Port F) (r : State X l) (f : Family) : Engine → ReaderStep Bool
  | .plain => ReaderStep.bit false
  | .horn k => ReaderStep.bit (!propTest P r f k)
  | .path => walkRequest (localMachine P r f)
  | .counterexample => imageTest P r f

theorem nested_eq (P : Port F) (r : State X l) (f : Family) (b : Engine) :
    nested P r f b = localBit P r f b := by
  cases b <;> simp only [nested,localBit,localMachine_eq,imageTest,checkImage,propTest,
    pass_eq,Wire.horn,(inner_run P _).1]
  funext s
  simp only [imageTest,checkImage,(inner_run P _).1]

end Grid.Physical.Dispatch
