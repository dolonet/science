import Grid.CookCostOutput
import Grid.MatchCostPolynomial

/-! A direct interface between the tableau writer and the input parser
for the matching reduction. Each literal ends in a sign token. -/
namespace Grid.Pipeline
open Complexity Complexity.ThreeSAT Complexity.CookTableau MatchCost

def prefixDigits : ℕ → ℕ → List Token → List Token
  | 0, _, rest => rest
  | w+1, n, rest => prefixDigits w (n/2) (.digit (decide (n%2 = 1)) :: rest)

theorem prefix_read (w n : ℕ) (h : n < 2^w) (rest : List Token) :
    readLiterals (prefixDigits (w+1) n rest) 0 false = readLiterals rest n true := by
  induction w generalizing n rest with
  | zero =>
    have : n = 0 := by simp at h; exact h
    subst n
    rfl
  | succ w ih =>
    rw [prefixDigits,ih,readLiterals]
    · have h' : 2*(n/2)+(decide (n%2 = 1)).toNat = n := by
        by_cases he : n%2 = 1 <;> simp [he] <;> omega
      rw [h']
    · rw [pow_succ] at h
      omega

def putLit (x : Literal n) (rest : List Token) :=
  prefixDigits (n.size+1) x.1.val (.sign x.2 :: rest)

def eraseLit (x : Literal n) : RawLiteral := (x.1.val,x.2)

theorem put_read (x : Literal n) (rest : List Token) :
    readLiterals (putLit x rest) 0 false =
      (readLiterals rest 0 false).map (eraseLit x :: ·) := by
  rw [putLit,prefix_read _ _ (x.1.isLt.trans (Nat.lt_size_self n)),readLiterals]
  rfl

def eraseClause (c : Clause n) : RawClause :=
  (eraseLit c.1,eraseLit c.2.1,eraseLit c.2.2)

def putAll : List (Clause n) → List Token
  | [] => []
  | c :: tail => putLit c.1 (putLit c.2.1 (putLit c.2.2 (putAll tail)))

def flatten : List RawClause → List RawLiteral
  | [] => []
  | c :: cs => c.1 :: c.2.1 :: c.2.2 :: flatten cs

theorem put_all_read (cs : List (Clause n)) :
    readLiterals (putAll cs) 0 false = some (flatten (cs.map eraseClause)) := by
  induction cs with
  | nil => rfl
  | cons c cs ih => rw [putAll,put_read,put_read,put_read,ih]; rfl

theorem group_flatten (cs : List RawClause) :
    groupClauses (flatten cs) = some cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih => rw [flatten,groupClauses,ih]; rfl

def transmit (C : ClauseStream) := encodeTokens (putAll C.clauses)

theorem receive (C : ClauseStream) :
    parseBits (transmit C) = some (C.clauses.map eraseClause) := by
  simp [parseBits,transmit,tokens_roundtrip,parse,put_all_read,group_flatten]

theorem prefix_length (w n : ℕ) (rest : List Token) :
    (prefixDigits w n rest).length = rest.length+w := by
  induction w generalizing n rest with
  | zero => rfl
  | succ w ih => rw [prefixDigits,ih,List.length_cons]; omega

theorem put_length (cs : List (Clause n)) :
    (putAll cs).length = cs.length*(3*(n.size+2)) := by
  induction cs with
  | nil => simp [putAll]
  | cons c cs ih =>
    simp only [putAll,putLit,prefix_length,List.length_cons,ih,Nat.succ_mul]
    omega

theorem encode_length (xs : List Token) : (encodeTokens xs).length = 2*xs.length := by
  induction xs with
  | nil => rfl
  | cons t xs ih =>
    unfold encodeTokens at *
    cases t <;> simp [Token.bits,ih,Nat.mul_succ]

theorem transmit_length (C : ClauseStream) :
    (transmit C).length = 2*(C.clauses.length*(3*(C.variableCount.size+2))) := by
  rw [transmit,encode_length,put_length]

end Grid.Pipeline
