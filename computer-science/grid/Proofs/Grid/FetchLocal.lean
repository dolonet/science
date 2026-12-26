import Grid.FetchWalk

/-! Local request charges count calls to the nested evaluator.
Each activation scan asks one question per cell. A propagation
round fills exactly one vector and replaces the previous one. -/
namespace Grid.Physical.Fetch
open Finset Succinct SuccinctCost Scan
open ScanDigits (SignedRow signedSum)
variable {d B : ℕ} {n : Fin d → ℤ}
variable {X : Finset (Point (Fin d))} {l : List (Raw (Fin d) B)}
variable {D : Tape X l} {k i j : ℕ}
variable {E : Tape (screen n) l}
variable {b : Engine}
variable {F : Book D}
open Wire Dispatch

open SignedHorn

def vectors (P : Port F) (r : State X l) (f : Family) (k : Kind) :
    ℕ → Meter (Vec X)
  | 0 => ⟨fill (fun _ => false),0⟩
  | m+1 =>
    let z := vectors P r f k m
    ⟨fill (fun j => getBit P r f (.propagate k z.value j)),z.reads+X.card⟩

theorem vectors_spec (P : Port F) (r : State X l) (f : Family) (k : Kind) (m : ℕ) :
    vectors P r f k m = ⟨fillRounds P r f k m,m*X.card⟩ := by
  induction m with
  | zero => simp [vectors,fillRounds]
  | succ m ih => simp only [vectors,ih,Nat.succ_mul,fillRounds,(perform_spec P _ _ _).1,formula]

def requestCall (P : Port F) (r : State X l) (f : Family) :
    Engine → List Bool → Meter (Bool × List Bool)
  | .plain,s => ⟨(false,s),0⟩
  | .horn k,s =>
    let v := vectors P r f k ((limit P r f).val / 2)
    ⟨(!getBit P r f (.final k v.value),s),X.card+v.reads+1⟩
  | .path,s => pathCall P r f s
  | .counterexample,s => ⟨(getBit P r f (.image (s.take X.card)),s.drop X.card),1⟩

def jobCap (M : ℕ) := M*M+5*M+4

theorem request_spec (P : Port F) (r : State X l) (f : Family) (b : Engine) (s : List Bool) :
    (requestCall P r f b s).value = localBit P r f b s ∧
    (requestCall P r f b s).reads ≤ jobCap P.bits.length := by
  have hb : B ≤ P.bits.length := P.valid.symm ▸ BookTape.bookTape_bound F
  have hc := D.listing.cells.trans hb
  unfold jobCap
  cases b with
  | plain => exact ⟨rfl,Nat.zero_le _⟩
  | path => exact ⟨(pathCall_spec P r f s).1,(pathCall_spec P r f s).2.trans (by nlinarith)⟩
  | counterexample =>
    simp only [requestCall,(perform_spec P _ _ _).1]
    exact ⟨rfl,by nlinarith⟩
  | horn k =>
    simp only [requestCall,vectors_spec,limit_eq,(perform_spec P _ _ _).1]
    have hh : (Wire.path P r f).fuel.val < 2*X.card+1 := (Wire.path P r f).fuel.isLt
    have hl : (Wire.path P r f).fuel.val / 2 ≤ P.bits.length := by omega
    have := Nat.mul_le_mul hl hc
    exact ⟨rfl,by omega⟩

def act (P : Port F) (b : Engine) : Action (Op X l)
  | .bit x => ReaderStep.bit x
  | .equal a c => ReaderStep.bit
      (((BookTape.compareBookInput (d:=d) P.bits a c).map ScanDigits.Comparison.equal).getD false)
  | .check r f => fun s => (requestCall P r f b s).value

theorem act_eq (P : Port F) (b : Engine) : act P b = operation P b := by
  funext a s
  cases a with
  | check r f => exact (request_spec P r f b s).1
  | _ => rfl

end Grid.Physical.Fetch
