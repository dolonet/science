import Grid.GreedyRunGuardMachine

/-! A guarded input can be served without allocating its fourfold
copy. The zero half sweeps the physical input backwards; the
interleaved half sweeps it forwards. -/
namespace Grid.GreedyRun.Virtual
open ApproxRun

inductive Zone
  | before | lowEven | lowOdd | highEven | highOdd | after
  deriving DecidableEq, Repr

def blank : Mark → Bool
  | .blank => true
  | _ => false

def readAt (bits : List Bool) (p : ℤ) : Mark :=
  if p < 0 then .blank else ((bits.get? p.toNat).map Mark.bit).getD .blank

theorem blank_readAt (bits : List Bool) (p : ℤ) :
    blank (readAt bits p) = true ↔ p < 0 ∨ (bits.length : ℤ) ≤ p := by
  by_cases hn : p < 0
  · simp [readAt,hn,blank]
  · have hp : (p.toNat : ℤ) = p := Int.toNat_of_nonneg (le_of_not_gt hn)
    cases h : bits.get? p.toNat with
    | none =>
      have hn' := List.get?_eq_none.mp h
      have hb : (bits.length : ℤ) ≤ p := hp ▸ Int.ofNat_le.mpr hn'
      simp [readAt,hn,h,blank,hb]
    | some b =>
      have hn' : p.toNat < bits.length := Nat.lt_of_not_ge (fun hl => by
        rw [List.get?_eq_none.mpr hl] at h; contradiction)
      have hb : ¬ (bits.length : ℤ) ≤ p := by omega
      cases b <;> simp [readAt,hn,h,Mark.bit,blank,hb]

def invariant (L : ℤ) (z : Zone) (v p : ℤ) : Prop :=
  match z with
  | .before => v < 0 ∧ p = L-1-v
  | .lowEven => 0 ≤ v ∧ v < 2*L ∧ v%2 = 0 ∧ p = L-1-v/2
  | .lowOdd => 0 ≤ v ∧ v < 2*L ∧ v%2 = 1 ∧ p = L-1-v/2
  | .highEven => 2*L ≤ v ∧ v < 4*L ∧ v%2 = 0 ∧ p = v/2-L
  | .highOdd => 2*L ≤ v ∧ v < 4*L ∧ v%2 = 1 ∧ p = v/2-L
  | .after => 4*L ≤ v ∧ p = v-3*L

def mark : Zone → Mark → Mark
  | .before, _ | .after, _ => .blank
  | .highOdd, x => x
  | _, _ => .zero

/-- The receiving head's only operations are reading its current cell
and moving one cell left or right. Every transition uses at most two
physical motions. -/
def advance {σ : Type} (get : σ → Mark) (left right : σ → σ)
    (z : Zone) (p : σ) : Move → Zone × σ
  | .stay => (z,p)
  | .left => match z with
    | .before => (.before,right p)
    | .lowEven => let q := right p; (if blank (get q) then .before else .lowOdd,q)
    | .lowOdd => (.lowEven,p)
    | .highEven => let q := left p; if blank (get q) then (.lowOdd,right q) else (.highOdd,q)
    | .highOdd => (.highEven,p)
    | .after => let q := left p; (if blank (get q) then .after else .highOdd,q)
  | .right => match z with
    | .before => let q := left p; (if blank (get q) then .before else .lowEven,q)
    | .lowEven => (.lowOdd,p)
    | .lowOdd => let q := left p; if blank (get q) then (.highEven,right q) else (.lowEven,q)
    | .highEven => (.highOdd,p)
    | .highOdd => let q := right p; (if blank (get q) then .after else .highEven,q)
    | .after => (.after,right p)

def offset : Move → ℤ
  | .stay => 0
  | .left => -1
  | .right => 1

def stepPos (bits : List Bool) (z : Zone) (p : ℤ) (mv : Move) :=
  advance (readAt bits) (·-1) (·+1) z p mv

theorem advance_correct (bits : List Bool) (hn : 0 < bits.length) {z v p}
    (hl : invariant bits.length z v p) (mv : Move) :
    let next := stepPos bits z p mv
    invariant bits.length next.1 (v+offset mv) next.2 := by
  cases mv <;> cases z <;> simp only [stepPos,advance,offset,blank_readAt] at * <;>
    (try split_ifs at *) <;> simp only [invariant] at * <;> omega

end Grid.GreedyRun.Virtual
