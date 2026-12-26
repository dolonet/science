import Grid.CookCostExpansion
import Mathlib.Tactic.Ring

/-! List-machine accounting for expanded triples, numbering, and writing
the Boolean payload. Address arithmetic and source tableau construction
are outside this output-stage list-machine cost. -/
namespace Grid.Complexity.CookTableau
open ThreeSAT (Clause)

def scanNumbering (e : α ≃ Fin n) (C : WideCNF α) (W : ℕ) :
    Scan (List (Clause (n+C.length*(W+1)))) :=
  let step := scanExpansion C W
  let numbered := Scan.bind step.value (fun c => ⟨[renameTriple (number e C W) c],1⟩)
  ⟨numbered.value,step.visits+numbered.visits⟩

@[simp] theorem scanNumbering_value (e : α ≃ Fin n) (C : WideCNF α) (W : ℕ)
    (h : ∀ j, (getClause C j).length ≤ W) :
    (scanNumbering e C W).value = (numberedStream e C W h).clauses := by
  simp only [scanNumbering,Scan.bind_value,scanExpansion_value C W h,numberedStream]
  induction expand C W h with
  | nil => rfl
  | cons c cs ih =>
    change renameTriple (number e C W) c :: cs.bind
      (fun d => [renameTriple (number e C W) d]) = _
    rw [List.map_cons,ih]

theorem scanNumbering_visits (e : α ≃ Fin n) (C : WideCNF α) (W : ℕ)
    (h : ∀ j, (getClause C j).length ≤ W) :
    (scanNumbering e C W).visits ≤ C.length*(C.length+W*(W+19)+11+(3*W+2)+3) +
      C.length*(3*W+2)*4+3 := by
  have he := scanExpansion_visits C W h
  have hn := Scan.bind_visits (scanExpansion C W).value
    (fun c => ⟨[renameTriple (number e C W) c],1⟩) 1 1 (fun _ _ => ⟨le_rfl,le_rfl⟩)
  have hl := expand_length C W h
  rw [scanExpansion_value C W h] at hn
  change _ ≤ (expand C W h).length*4+1 at hn
  change (scanExpansion C W).visits + _ ≤ _
  rw [scanExpansion_value C W h]
  omega

def scanPayload (cs : List (Clause n)) : Scan (List Bool) :=
  Scan.bind cs fun c =>
    let bs := clauseBits c
    ⟨bs,4*bs.length+4⟩

@[simp] theorem scanPayload_value (out : ClauseStream) :
    (scanPayload out.clauses).value = out.payload := by
  simp [scanPayload,ClauseStream.payload]

theorem scanPayload_visits (cs : List (Clause n)) :
    (scanPayload cs).visits ≤ cs.length*(15*(addressWidth n+1)+6)+1 := by
  have hb := Scan.bind_visits cs (fun c => ⟨clauseBits c,4*(clauseBits c).length+4⟩)
    (4*(3*(addressWidth n+1))+4) (3*(addressWidth n+1))
    (fun c _ => by simp)
  have heq : 4*(3*(addressWidth n+1))+4 + 3*(addressWidth n+1) + 2 =
      15*(addressWidth n+1)+6 := by omega
  rw [heq] at hb
  exact hb

def scanOutput (P : ListedMachine q a) (zero one : Fin a) (input : List Bool) (T : ℕ) :
    Scan (List Bool) :=
  let M := P.toMachine.padded
  let symbols := inputSymbols zero one input
  let B := band symbols.length T
  let step := scanNumbering (variableNumber q a (P.instructions.length+a) T B)
    (tableau M symbols T) (maxWidth q a (P.instructions.length+a) B)
  let bits := scanPayload step.value
  ⟨bits.value,step.visits+bits.visits⟩

@[simp] theorem scanOutput_value (P : ListedMachine q a) (zero one : Fin a)
    (input : List Bool) (T : ℕ) :
    (scanOutput P zero one input T).value = (emit P zero one input T).payload := by
  unfold scanOutput emit
  dsimp only
  rw [scanNumbering_value _ _ _ (fun j => tableau_width _ _ _ _ (List.get_mem _ _ j.isLt))]
  exact scanPayload_value _

def outputWork (N W V : ℕ) : ℕ :=
  N*(N+W*(W+19)+11+(3*W+2)+3) + N*(3*W+2)*(15*(V+2)+10)+4

theorem scanOutput_visits (P : ListedMachine q a) (zero one : Fin a)
    (input : List Bool) (T : ℕ) :
    let r := P.instructions.length+a
    let B := band input.length T
    let W := maxWidth q a r B
    let N := tableauBound q a r T B
    let V := baseVariables q a r T B+N*(W+1)
    (scanOutput P zero one input T).visits ≤ outputWork N W V := by
  let symbols := inputSymbols zero one input
  let M := P.toMachine.padded
  let C := tableau M symbols T
  let B := band symbols.length T
  let W := maxWidth q a (P.instructions.length+a) B
  let e := variableNumber q a (P.instructions.length+a) T B
  let N := tableauBound q a (P.instructions.length+a) T B
  let V := baseVariables q a (P.instructions.length+a) T B+N*(W+1)
  have h : ∀ j, (getClause C j).length ≤ W := fun j =>
    tableau_width M symbols T _ (List.get_mem _ _ j.isLt)
  have hCN : C.length ≤ N := tableau_length M symbols T
  have hC : (numberedStream e C W h).clauses.length ≤ N*(3*W+2) := by
    simpa [numberedStream] using (expand_length C W h).trans (Nat.mul_le_mul_right _ hCN)
  have hV : (numberedStream e C W h).variableCount ≤ V :=
    Nat.add_le_add_left (Nat.mul_le_mul_right _ hCN) _
  have hn := scanNumbering_visits e C W h
  have hp := scanPayload_visits (scanNumbering e C W).value
  rw [scanNumbering_value e C W h] at hp
  have hw : addressWidth (numberedStream e C W h).variableCount+1 ≤ V+2 := by
    unfold addressWidth
    have hh := Nat.log2_le_self (numberedStream e C W h).variableCount
    omega
  have hp' := hp.trans (Nat.add_le_add_right
    (Nat.mul_le_mul hC (Nat.add_le_add_right (Nat.mul_le_mul_left 15 hw) 6)) 1)
  have hh := Nat.mul_le_mul hCN
    (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.add_le_add_right hCN (W*(W+19))) 11) (3*W+2)) 3)
  have hn' := Nat.mul_le_mul_right ((3*W+2)*4) hCN
  simp only [← Nat.mul_assoc] at hn'
  have hWork : (scanNumbering e C W).visits +
      (scanPayload (scanNumbering e C W).value).visits ≤ outputWork N W V := by
    rw [scanNumbering_value e C W h]
    refine (Nat.add_le_add hn hp').trans ?_
    calc
      _ ≤ N*(N+W*(W+19)+11+(3*W+2)+3) +
          N*(3*W+2)*4 + N*(3*W+2)*(15*(V+2)+6)+4 := by omega
      _ = outputWork N W V := by unfold outputWork; ring
  unfold scanOutput
  dsimp only
  simpa only [N,W,V,B,symbols,inputSymbols,List.length_map] using hWork

end Grid.Complexity.CookTableau
