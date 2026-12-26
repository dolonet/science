import Grid.CookBitArith

/-! Address expressions for the actual tableau variables and prefix
flags. Addition and multiplication in these expressions run on words. -/
namespace Grid.Pipeline.Binary
open Complexity.ThreeSAT Complexity.CookTableau
open WordExpr (lit)

private def productIndex (radix : WordExpr) (i : ℕ) (j : WordExpr) :=
  WordExpr.plus j (.times radix (lit i))

private def timeStates (T q : ℕ) := WordExpr.times (lit (T+1)) (lit q)
private def timeHeads (T B : ℕ) := WordExpr.times (lit (T+1)) (lit B)
private def tapeStride (B a : ℕ) := WordExpr.times (lit B) (lit a)
private def timeTape (T B a : ℕ) := WordExpr.times (lit (T+1)) (tapeStride B a)

private def totalBase (q a r T B : ℕ) :=
  WordExpr.plus (.plus (timeStates T q) (timeHeads T B))
    (.plus (timeTape T B a) (.times (lit T) (lit r)))

def addressExpr {q a r T B : ℕ} (C : WideCNF (Variables q a r T B)) (W : ℕ) :
    Variables q a r T B ⊕ Aux C W → WordExpr
  | .inl (.inl (.inl (t,s))) => productIndex (lit q) t.val (lit s.val)
  | .inl (.inl (.inr (t,p))) =>
    .plus (timeStates T q) (productIndex (lit B) t.val (lit p.val))
  | .inl (.inr (.inl (t,p,s))) =>
    .plus (.plus (timeStates T q) (timeHeads T B))
      (productIndex (tapeStride B a) t.val (productIndex (lit a) p.val (lit s.val)))
  | .inl (.inr (.inr (t,k))) =>
    .plus (.plus (timeStates T q) (timeHeads T B))
      (.plus (timeTape T B a) (productIndex (lit r) t.val (lit k.val)))
  | .inr (j,k) =>
    .plus (totalBase q a r T B) (productIndex (lit (W+1)) j.val (lit k.val))

theorem addressExpr_denote {q a r T B : ℕ} (C : WideCNF (Variables q a r T B)) (W : ℕ)
    (x : Variables q a r T B ⊕ Aux C W) :
    (addressExpr C W x).denote = (number (variableNumber q a r T B) C W x).val := by
  rcases x with ((⟨t,s⟩ | ⟨t,p⟩) | (⟨t,p,s⟩ | ⟨t,k⟩)) | ⟨j,k⟩
  all_goals
    simp [addressExpr,productIndex,timeStates,timeHeads,timeTape,tapeStride,totalBase,
      number,variableNumber,finSumFinEquiv,finProdFinEquiv,Fin.castAdd,Fin.castLE,Fin.natAdd,
      baseVariables]; rfl

def addressScale (q a r T B C W : ℕ) : ℕ := q+a+r+T+B+C+W+2

theorem addressExpr_shape {q a r T B : ℕ} (C : WideCNF (Variables q a r T B)) (W : ℕ)
    (x : Variables q a r T B ⊕ Aux C W) :
    (addressExpr C W x).nodes ≤ 23 ∧
      (addressExpr C W x).width ≤ 64*addressScale q a r T B C.length W := by
  rcases x with ((⟨t,s⟩ | ⟨t,p⟩) | (⟨t,p,s⟩ | ⟨t,k⟩)) | ⟨j,k⟩
  all_goals
    simp only [addressExpr,productIndex,timeStates,timeHeads,timeTape,tapeStride,totalBase,
      WordExpr.nodes,WordExpr.width,lit,ofNat_length,addressScale]
    constructor
    · decide
    · have hq := Nat.log2_le_self q
      have ha := Nat.log2_le_self a
      have hr := Nat.log2_le_self r
      have ht := Nat.log2_le_self T
      have ht' := Nat.log2_le_self (T+1)
      have hb := Nat.log2_le_self B
      have hw := Nat.log2_le_self (W+1)
      all_goals first | omega | done
      all_goals try (have h₁ := t.isLt; have h₂ := Nat.log2_le_self t.val; skip)
      all_goals try (have h₁ := s.isLt; have h₂ := Nat.log2_le_self s.val; skip)
      all_goals try (have h₁ := p.isLt; have h₂ := Nat.log2_le_self p.val; skip)
      all_goals try (have h₁ := k.isLt; have h₂ := Nat.log2_le_self k.val; skip)
      all_goals try (have h₁ := j.isLt; have h₂ := Nat.log2_le_self j.val; skip)
      all_goals omega

theorem addressExpr_visits {q a r T B : ℕ} (C : WideCNF (Variables q a r T B)) (W : ℕ)
    (x : Variables q a r T B ⊕ Aux C W) :
    (addressExpr C W x).encode.visits ≤
      23*(wordPrice (64*addressScale q a r T B C.length W)+1) := by
  obtain ⟨hn,hw⟩ := addressExpr_shape C W x
  refine ((addressExpr C W x).encode_visits).trans ?_
  unfold wordPrice
  gcongr

end Grid.Pipeline.Binary
