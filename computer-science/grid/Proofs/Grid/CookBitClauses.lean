import Grid.CookBitNumber

/-! The width-three list with addresses built by the bit arithmetic. -/
namespace Grid.Pipeline.Binary
open Complexity.ThreeSAT Complexity.CookTableau MatchCost

def rawWordClause (c : WordClause) : RawClause :=
  (asRaw c.1,asRaw c.2.1,asRaw c.2.2)

def scanAddress {q a r T B : ℕ} (C : WideCNF (Variables q a r T B)) (W : ℕ)
    (l : Lit (Variables q a r T B ⊕ Aux C W)) : Scan WordLit :=
  let step := (addressExpr C W l.1).encode
  ⟨(step.value,l.2),step.visits+1⟩

@[simp] theorem scanAddress_value {q a r T B : ℕ} (C : WideCNF (Variables q a r T B)) (W : ℕ)
    (l : Lit (Variables q a r T B ⊕ Aux C W)) :
    asRaw (scanAddress C W l).value = eraseLit (renameLit (number (variableNumber q a r T B) C W) l) := by
  simp [scanAddress,asRaw,eraseLit,renameLit,addressExpr_denote]

def scanTriple {q a r T B : ℕ} (C : WideCNF (Variables q a r T B)) (W : ℕ)
    (c : Triple (Variables q a r T B ⊕ Aux C W)) : Scan (List WordClause) :=
  let x := scanAddress C W c.1
  let y := scanAddress C W c.2.1
  let z := scanAddress C W c.2.2
  ⟨[(x.value,y.value,z.value)],x.visits+y.visits+z.visits+1⟩

@[simp] theorem scanTriple_value {q a r T B : ℕ} (C : WideCNF (Variables q a r T B)) (W : ℕ)
    (c : Triple (Variables q a r T B ⊕ Aux C W)) :
    (scanTriple C W c).value.map rawWordClause =
      [eraseClause (renameTriple (number (variableNumber q a r T B) C W) c)] := by
  simp [scanTriple,rawWordClause,renameTriple,eraseClause]

def triplePrice (scale : ℕ) : ℕ := 69*(wordPrice (64*scale)+1)+4

theorem scanTriple_visits {q a r T B : ℕ} (C : WideCNF (Variables q a r T B)) (W : ℕ)
    (c : Triple (Variables q a r T B ⊕ Aux C W)) :
    (scanTriple C W c).visits ≤ triplePrice (addressScale q a r T B C.length W) := by
  have hx := addressExpr_visits C W c.1.1
  have hy := addressExpr_visits C W c.2.1.1
  have hz := addressExpr_visits C W c.2.2.1
  unfold scanTriple scanAddress triplePrice
  dsimp only
  omega

def scanWordClauses {q a r T B : ℕ} (C : WideCNF (Variables q a r T B)) (W : ℕ) :
    Scan (List WordClause) :=
  let step := scanExpansion C W
  let encoded := Scan.bind step.value (scanTriple C W)
  ⟨encoded.value,step.visits+encoded.visits⟩

private theorem raw_scan_map {q a r T B : ℕ} (C : WideCNF (Variables q a r T B)) (W : ℕ)
    (cs : List (Triple (Variables q a r T B ⊕ Aux C W))) :
    ((Scan.bind cs (scanTriple C W)).value.map rawWordClause) =
      (cs.map (renameTriple (number (variableNumber q a r T B) C W))).map eraseClause := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    change (((scanTriple C W c).value ++ (Scan.bind cs (scanTriple C W)).value)).map
      rawWordClause = _
    simp only [List.map_append,scanTriple_value,ih,List.map_cons,List.singleton_append]

theorem scanWordClauses_value {q a r T B : ℕ} (C : WideCNF (Variables q a r T B)) (W : ℕ)
    (h : ∀ j, (getClause C j).length ≤ W) :
    (scanWordClauses C W).value.map rawWordClause =
      (numberedStream (variableNumber q a r T B) C W h).clauses.map eraseClause := by
  unfold scanWordClauses
  dsimp only
  rw [scanExpansion_value C W h,raw_scan_map]
  rfl

theorem scanWordClauses_visits {q a r T B : ℕ} (C : WideCNF (Variables q a r T B)) (W : ℕ)
    (h : ∀ j, (getClause C j).length ≤ W) :
    (scanWordClauses C W).visits ≤ C.length*(C.length+W*(W+19)+11+(3*W+2)+3)+
      C.length*(3*W+2)*(triplePrice (addressScale q a r T B C.length W)+3)+3 := by
  have ha := scanExpansion_visits C W h
  have hb := Scan.bind_visits (scanExpansion C W).value (scanTriple C W)
    (triplePrice (addressScale q a r T B C.length W)) 1
    (fun c _ => ⟨scanTriple_visits C W c,le_rfl⟩)
  rw [scanExpansion_value C W h] at hb
  have hc := (expand_length C W h)
  let K := triplePrice (addressScale q a r T B C.length W)+3
  have hb' := hb.trans (Nat.add_le_add_right (Nat.mul_le_mul_right K hc) 1)
  unfold scanWordClauses
  dsimp only
  rw [scanExpansion_value C W h]
  change _ ≤ C.length*(C.length+W*(W+19)+11+(3*W+2)+3)+C.length*(3*W+2)*K+3
  omega

end Grid.Pipeline.Binary
