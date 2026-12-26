import Grid.GuardRunRead
import Grid.RegLocalWords
import Grid.CircuitRunArithmetic
import Grid.BudgetRunPolynomial

/-! The built-in policies use finite binary comparisons. A total
width test uses one ripple addition and one comparison. Both are
performed using words large enough for the values being tested. -/
namespace Grid.GuardRun
open Grid.Complexity.CookTableau (Scan)
open Grid.RectReader Grid.ScanDigits Grid.BookTape Grid.CircuitRun Grid.BudgetRun
open Grid.Physical.Static (Limit)

def compareWidth (a b : ℕ) := max (binarySize a) (binarySize b)

theorem compareWidth_fits_left (a b : ℕ) : a < 2^compareWidth a b := by
  rw [compareWidth,binarySize_spec,binarySize_spec]
  exact (Nat.lt_size_self a).trans_le (Nat.pow_le_pow_right (by decide) (le_max_left ..))

theorem compareWidth_fits_right (a b : ℕ) : b < 2^compareWidth a b := by
  rw [compareWidth,binarySize_spec,binarySize_spec]
  exact (Nat.lt_size_self b).trans_le (Nat.pow_le_pow_right (by decide) (le_max_right ..))

def leScan (a b : ℕ) : Scan Bool :=
  let w := compareWidth a b
  let x := RegLocal.word w a
  let y := RegLocal.word w b
  ⟨x.le y,8*w+4⟩

@[simp] theorem leScan_value (a b : ℕ) : (leScan a b).value = decide (a ≤ b) := by
  apply Bool.eq_iff_iff.mpr
  dsimp only [leScan]
  rw [Word.le_spec,RegLocal.word_value (compareWidth_fits_left a b),
    RegLocal.word_value (compareWidth_fits_right a b),decide_eq_true_eq]

def sumWidth (a b k : ℕ) := max (compareWidth a b) (binarySize k)+1

theorem sumWidth_fits (a b k : ℕ) : a+b < 2^sumWidth a b k ∧ k < 2^sumWidth a b k := by
  have ha := compareWidth_fits_left a b
  have hb := compareWidth_fits_right a b
  have hk := Nat.lt_size_self k
  let w := max (compareWidth a b) (binarySize k)
  have he : 2^compareWidth a b ≤ 2^w := Nat.pow_le_pow_right (by decide) (le_max_left ..)
  have hk' : 2^k.size ≤ 2^w := Nat.pow_le_pow_right (by decide)
    (by change k.size ≤ max (compareWidth a b) (binarySize k); rw [binarySize_spec]; exact le_max_right ..)
  change a+b < 2^(w+1) ∧ k < 2^(w+1)
  rw [pow_succ]
  have h₁ := ha.trans_le he
  have h₂ := hb.trans_le he
  have h₃ := hk.trans_le hk'
  omega

def sumLeScan (a b k : ℕ) : Scan Bool :=
  let w := sumWidth a b k
  let x := RegLocal.word w a
  let y := RegLocal.word w b
  let z := RegLocal.word w k
  let r := x.add y
  ⟨(r.map (fun sum => sum.le z)).getD false,16*w+8⟩

@[simp] theorem sumLeScan_value (a b k : ℕ) : (sumLeScan a b k).value = decide (a+b ≤ k) := by
  let w := sumWidth a b k
  obtain ⟨hs,hk⟩ := sumWidth_fits a b k
  have ha : a < 2^w := (Nat.le_add_right ..).trans_lt hs
  have hb : b < 2^w := (Nat.le_add_left ..).trans_lt hs
  have he : (RegLocal.word w a).value+(RegLocal.word w b).value < 2^w := by
    rw [RegLocal.word_value ha,RegLocal.word_value hb]; exact hs
  dsimp only [sumLeScan]
  rw [Word.add_exact _ _ he]
  dsimp only [Option.map,Option.getD]
  apply Bool.eq_iff_iff.mpr
  rw [Word.le_spec,Word.ofNat_value he,RegLocal.word_value ha,RegLocal.word_value hb,
    RegLocal.word_value hk,decide_eq_true_eq]

def policyScan : Limit → ℕ → ℕ → Scan Bool
  | .any,_,_ => ⟨true,1⟩
  | .widthTwo,a,b => sumLeScan a b 2
  | .widthThree,a,b => sumLeScan a b 3
  | .signs i j,a,b =>
    let x := leScan a i
    let y := leScan b j
    ⟨x.value && y.value,x.visits+y.visits+1⟩

@[simp] theorem policyScan_value (l : Limit) (a b : ℕ) : (policyScan l a b).value = l.policy a b := by
  cases l with
  | any => rfl
  | widthTwo | widthThree => simp only [policyScan,sumLeScan_value,Limit.policy,widthAtMost]
  | signs i j =>
    apply Bool.eq_iff_iff.mpr
    simp only [policyScan,leScan_value,Limit.policy,signsAtMost,Bool.and_eq_true,decide_eq_true_eq]

def policyConstant : Limit → ℕ
  | .signs i j => i+j+8
  | _ => 8

def policyCap (l : Limit) (M : ℕ) := 64*(M+policyConstant l)

theorem digitWidth_le (a : ℕ) : binarySize a ≤ a := (binarySize_spec _).trans_le (BookTape.size_le_nat _)

theorem leScan_visits (a b M : ℕ) (ha : a ≤ M) : (leScan a b).visits ≤ 8*(M+b)+4 := by
  have hw : compareWidth a b ≤ M+b := max_le ((digitWidth_le a).trans (ha.trans (Nat.le_add_right ..)))
    ((digitWidth_le b).trans (Nat.le_add_left ..))
  exact Nat.add_le_add_right (Nat.mul_le_mul_left 8 hw) 4

theorem sumLeScan_visits (a b k M : ℕ) (ha : a ≤ M) (hb : b ≤ M) :
    (sumLeScan a b k).visits ≤ 16*(M+k+1)+8 := by
  have hw : compareWidth a b ≤ M := max_le ((digitWidth_le a).trans ha) ((digitWidth_le b).trans hb)
  have h : sumWidth a b k ≤ M+k+1 := Nat.add_le_add_right
    (max_le (hw.trans (Nat.le_add_right ..)) ((digitWidth_le k).trans (Nat.le_add_left ..))) 1
  exact Nat.add_le_add_right (Nat.mul_le_mul_left 16 h) 8

theorem policyScan_visits (l : Limit) (M a b : ℕ) (ha : a ≤ M) (hb : b ≤ M) :
    (policyScan l a b).visits ≤ policyCap l M := by
  cases l with
  | any => change 1 ≤ 64*(M+8); omega
  | widthTwo => exact (sumLeScan_visits a b 2 M ha hb).trans (by change _ ≤ 64*(M+8); omega)
  | widthThree => exact (sumLeScan_visits a b 3 M ha hb).trans (by change _ ≤ 64*(M+8); omega)
  | signs i j =>
    exact (Nat.add_le_add_right (Nat.add_le_add (leScan_visits a i M ha) (leScan_visits b j M hb)) 1).trans
      (by change _ ≤ 64*(M+(i+j+8)); omega)

def fixedPolicy (l : Limit) : PolicyMeter l.policy :=
  ⟨policyScan l,policyCap l,policyScan_value l,policyScan_visits l⟩

theorem policy_polynomial (l : Limit) : HasBound (fun M _ => policyCap l M) :=
  bound_mul (bound_const 64) (bound_add bound_first (bound_const (policyConstant l)))

end Grid.GuardRun
