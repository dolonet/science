import Grid.ThreeMatchingGenerated

/-! A direct input encoding. A token is two bits: its tag says whether
its bit contributes to a binary address or terminates a signed literal.
Three successive literals make one clause. -/
namespace Grid.MatchCost
open Complexity.ThreeSAT

inductive Token
  | digit (bit : Bool)
  | sign (bit : Bool)
  deriving DecidableEq

abbrev RawLiteral := ℕ × Bool
abbrev RawClause := RawLiteral × RawLiteral × RawLiteral

def readLiterals : List Token → ℕ → Bool → Option (List RawLiteral)
  | [], _, pending => if pending then none else some []
  | .digit b :: xs, a, _ => readLiterals xs (2*a+b.toNat) true
  | .sign b :: xs, a, _ => (readLiterals xs 0 false).map ((a,b) :: ·)

def groupClauses : List RawLiteral → Option (List RawClause)
  | [] => some []
  | a :: b :: c :: xs => (groupClauses xs).map ((a,b,c) :: ·)
  | _ => none

def parse (xs : List Token) : Option (List RawClause) :=
  (readLiterals xs 0 false).bind groupClauses

theorem read_length {xs : List Token} {a : ℕ} {p : Bool} {ls : List RawLiteral}
    (h : readLiterals xs a p = some ls) : ls.length ≤ xs.length := by
  induction xs generalizing a p ls with
  | nil =>
    cases p <;> simp [readLiterals] at h
    subst ls
    exact le_rfl
  | cons x xs ih =>
    cases x with
    | digit b => exact (ih (by simpa only [readLiterals] using h)).trans (Nat.le_succ _)
    | sign b =>
      cases he : readLiterals xs 0 false with
      | none => simp [readLiterals,he] at h
      | some r =>
        simp only [readLiterals,he,Option.map_some,Option.some.injEq] at h
        change some ((a,b)::r) = some ls at h
        injection h with h
        subst ls
        exact Nat.succ_le_succ (ih he)

theorem group_length {ls : List RawLiteral} {cs : List RawClause}
    (h : groupClauses ls = some cs) : 3*cs.length = ls.length := by
  cases ls with
  | nil => simp [groupClauses] at h; simp [← h]
  | cons a ls =>
    cases ls with
    | nil => simp [groupClauses] at h
    | cons b ls =>
      cases ls with
      | nil => simp [groupClauses] at h
      | cons c ls =>
        cases he : groupClauses ls with
        | none => simp [groupClauses,he] at h
        | some cs' =>
          simp only [groupClauses,he,Option.map_some,Option.some.injEq] at h
          change some ((a,b,c)::cs') = some cs at h
          injection h with h
          subst cs
          have hr := group_length he
          simp only [List.length_cons, Nat.mul_succ]
          omega
termination_by ls.length

theorem parse_length {xs : List Token} {cs : List RawClause}
    (h : parse xs = some cs) : 3*cs.length ≤ xs.length := by
  rw [parse] at h
  obtain ⟨ls,hl,hc⟩ := Option.bind_eq_some.mp h
  rw [group_length hc]
  exact read_length hl

def RawClause.cap (c : RawClause) : ℕ := max c.1.1 (max c.2.1.1 c.2.2.1)

def upper : List RawClause → ℕ
  | [] => 0
  | c :: cs => max (c.cap+1) (upper cs)

theorem cap_lt_upper {c : RawClause} {cs : List RawClause} (h : c ∈ cs) : c.cap < upper cs := by
  induction cs with
  | nil => contradiction
  | cons d cs ih =>
    rcases List.mem_cons.mp h with rfl|h
    · exact (Nat.lt_succ_self _).trans_le (le_max_left _ _)
    · exact (ih h).trans_le (le_max_right _ _)

def inputFormula (cs : List RawClause) : Formula (upper cs) cs.length := fun i =>
  let c := cs.get i
  have hc : c.cap < upper cs := cap_lt_upper (List.get_mem _ _ i.isLt)
  ((⟨c.1.1,(le_max_left ..).trans_lt hc⟩,c.1.2),
    (⟨c.2.1.1,((le_max_left ..).trans (le_max_right ..)).trans_lt hc⟩,c.2.1.2),
    (⟨c.2.2.1,((le_max_right ..).trans (le_max_right ..)).trans_lt hc⟩,c.2.2.2))

def Token.bits : Token → List Bool
  | .digit b => [false,b]
  | .sign b => [true,b]

def encodeTokens (xs : List Token) := xs.bind Token.bits

def decodeTokens : List Bool → Option (List Token)
  | [] => some []
  | t :: b :: xs => (decodeTokens xs).map ((if t then Token.sign b else Token.digit b) :: ·)
  | [_] => none

theorem tokens_roundtrip (xs : List Token) : decodeTokens (encodeTokens xs) = some xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => cases a <;> simp [encodeTokens,Token.bits,List.bind,decodeTokens] at ih ⊢ <;> aesop

def parseBits (bits : List Bool) := (decodeTokens bits).bind parse

theorem decoded_length {bits : List Bool} {xs : List Token}
    (h : decodeTokens bits = some xs) : 2*xs.length = bits.length := by
  cases bits with
  | nil => simp [decodeTokens] at h; simp [← h]
  | cons t bits =>
    cases bits with
    | nil => simp [decodeTokens] at h
    | cons b bits =>
      cases hr : decodeTokens bits with
      | none => simp [decodeTokens,hr] at h
      | some xs' =>
        simp only [decodeTokens,hr,Option.map_some,Option.some.injEq] at h
        change some ((if t then Token.sign b else Token.digit b)::xs') = some xs at h
        injection h with h
        subst xs
        have hh := decoded_length hr
        simp only [List.length_cons, Nat.mul_succ]
        omega
termination_by bits.length

theorem input_length {bits : List Bool} {cs : List RawClause}
    (h : parseBits bits = some cs) : 6*cs.length ≤ bits.length := by
  obtain ⟨xs,hx,hcs⟩ := Option.bind_eq_some.mp h
  have hg := parse_length hcs
  rw [← decoded_length hx]
  omega

end Grid.MatchCost
