import Grid.CookCostWidths

/-! A bit-list evaluator for the finite arithmetic expressions appearing
in Cook–Levin's variable addresses. The executable arithmetic uses
the binary kernels. The natural-number expression is its denotation. -/
namespace Grid.Pipeline.Binary
open Complexity.CookTableau (Scan)

def widthWord : ℕ → ℕ → List Bool
  | 0, _ => []
  | w+1, n => decide (n%2 = 1) :: widthWord w (n/2)

@[simp] theorem widthWord_length (w n : ℕ) : (widthWord w n).length = w := by
  induction w generalizing n with
  | zero => rfl
  | succ w ih => simp [widthWord,ih]

theorem widthWord_value (w n : ℕ) (hn : n < 2^w) :
    value (widthWord w n) = n := by
  induction w generalizing n with
  | zero =>
    have : n = 0 := by simp at hn; omega
    exact this.symm
  | succ w ih =>
    rw [pow_succ] at hn
    simp only [widthWord,value_cons]
    rw [ih (n/2) (by omega)]
    by_cases hr : n%2 = 1 <;> simp [hr] <;> omega

/-- Conversion at the typed natural-number boundary. Binary arithmetic
inside an expression uses only the stored words. -/
def ofNat (n : ℕ) : List Bool := widthWord (n.log2+1) n

@[simp] theorem ofNat_value (n : ℕ) : value (ofNat n) = n :=
  widthWord_value _ _ Nat.lt_log2_self

@[simp] theorem ofNat_length (n : ℕ) : (ofNat n).length = n.log2+1 :=
  widthWord_length _ _

inductive WordExpr
  | word (data : List Bool)
  | plus (x y : WordExpr)
  | times (x y : WordExpr)

namespace WordExpr

def lit (n : ℕ) : WordExpr := .word (ofNat n)

def denote : WordExpr → ℕ
  | .word data => value data
  | .plus x y => x.denote+y.denote
  | .times x y => x.denote*y.denote

@[simp] theorem denote_lit (n : ℕ) : (lit n).denote = n := ofNat_value n
@[simp] theorem denote_plus (x y : WordExpr) : (.plus x y : WordExpr).denote = x.denote+y.denote := rfl
@[simp] theorem denote_times (x y : WordExpr) : (.times x y : WordExpr).denote = x.denote*y.denote := rfl

def encode : WordExpr → Scan (List Bool)
  | .word data => ⟨data,1⟩
  | .plus x y =>
    let a := encode x
    let b := encode y
    let c := add false a.value b.value
    ⟨c.value,a.visits+b.visits+c.visits+1⟩
  | .times x y =>
    let a := encode x
    let b := encode y
    let c := multiply a.value b.value
    ⟨c.value,a.visits+b.visits+c.visits+1⟩

@[simp] theorem encode_value (e : WordExpr) : value e.encode.value = e.denote := by
  induction e with
  | word data => rfl
  | plus x y hx hy => simp [encode,add_value,denote,hx,hy]
  | times x y hx hy => simp [encode,multiply_value,denote,hx,hy]

def width : WordExpr → ℕ
  | .word data => data.length
  | .plus x y => x.width+y.width+1
  | .times x y => 2*x.width+y.width+1

def nodes : WordExpr → ℕ
  | .word _ => 1
  | .plus x y | .times x y => x.nodes+y.nodes+1

theorem encode_length (e : WordExpr) : e.encode.value.length ≤ e.width := by
  induction e with
  | word data => exact le_rfl
  | plus x y hx hy =>
    have h := add_length false x.encode.value y.encode.value
    simp only [encode,width]
    omega
  | times x y hx hy =>
    have h := multiply_length x.encode.value y.encode.value
    simp only [encode,width]
    omega

private theorem unit_mono {x y : ℕ} (h : x ≤ y) :
    wordPrice x+1 ≤ wordPrice y+1 := by
  unfold wordPrice
  gcongr

theorem encode_visits (e : WordExpr) :
    e.encode.visits ≤ e.nodes*(wordPrice e.width+1) := by
  induction e with
  | word data => simp [encode,nodes]
  | plus x y hx hy =>
    let w := (.plus x y : WordExpr).width
    have hl : x.width ≤ w := by dsimp only [w,width]; omega
    have hr : y.width ≤ w := by dsimp only [w,width]; omega
    have ha := hx.trans (Nat.mul_le_mul_left _ (unit_mono hl))
    have hb := hy.trans (Nat.mul_le_mul_left _ (unit_mono hr))
    have hc := (primitives_bounded x.encode.value y.encode.value
      (x.encode_length.trans hl) (y.encode_length.trans hr)).1
    change x.encode.visits+y.encode.visits+(add false x.encode.value y.encode.value).visits+1 ≤
      (x.nodes+y.nodes+1)*(wordPrice w+1)
    rw [Nat.add_mul,Nat.add_mul,one_mul]
    omega
  | times x y hx hy =>
    let w := (.times x y : WordExpr).width
    have hl : x.width ≤ w := by dsimp only [w,width]; omega
    have hr : y.width ≤ w := by dsimp only [w,width]; omega
    have ha := hx.trans (Nat.mul_le_mul_left _ (unit_mono hl))
    have hb := hy.trans (Nat.mul_le_mul_left _ (unit_mono hr))
    have hc := (primitives_bounded x.encode.value y.encode.value
      (x.encode_length.trans hl) (y.encode_length.trans hr)).2.2.1
    change x.encode.visits+y.encode.visits+(multiply x.encode.value y.encode.value).visits+1 ≤
      (x.nodes+y.nodes+1)*(wordPrice w+1)
    rw [Nat.add_mul,Nat.add_mul,one_mul]
    omega

end WordExpr
end Grid.Pipeline.Binary
