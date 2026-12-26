import Grid.CookCostScan

/-! List-machine accounting for the actual wide-clause expansion. -/
namespace Grid.Complexity.CookTableau
private def emitGate (a : Lit α) (p q : α) : List (Triple α) :=
  [pair (opposite a) (q,true),pair (p,false) (q,true),(a,(p,true),(q,false))]


private def safeSlot (C : WideCNF α) (W : ℕ) (j : Fin C.length) (k : ℕ) :
    α ⊕ Aux C W :=
  if hk : k ≤ W then slot C W j hk else slot C W j (Nat.zero_le W)

def scanGates (C : WideCNF α) (W : ℕ) (j : Fin C.length)
    (c : List (Lit α)) : Scan (List (Triple (α ⊕ Aux C W))) :=
  Scan.each c.length fun i =>
    let read := Scan.get c i
    ⟨emitGate (renameLit Sum.inl read.value)
      (safeSlot C W j i.val)
      (safeSlot C W j (i.val+1)), read.visits+12⟩

theorem scanGates_visits (C : WideCNF α) (W : ℕ) (j : Fin C.length)
    (c : List (Lit α)) (hc : c.length ≤ W) :
    (scanGates C W j c).visits ≤ W*(W+19)+2 := by
  refine (Scan.each_visits _ _ (W+13) 3 (fun i => ?_)).trans ?_
  · exact ⟨Nat.add_le_add_right ((Scan.get_visits c i).trans (Nat.add_le_add_right hc 1)) 12,le_rfl⟩
  · exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hc) 2

def scanClause (C : WideCNF α) (W : ℕ) (j : Fin C.length) :
    Scan (List (Triple (α ⊕ Aux C W))) :=
  let read := Scan.get C j
  let gs := scanGates C W j read.value
  ⟨[unit (slot C W j (k:=0) (Nat.zero_le _),false),
      unit (safeSlot C W j read.value.length,true)] ++ gs.value,read.visits+gs.visits+8⟩

@[simp] theorem scanClause_value (C : WideCNF α) (W : ℕ) (j : Fin C.length)
    (h : (getClause C j).length ≤ W) :
    (scanClause C W j).value = expandClause C W j h := by
  have hr : (Scan.get C j).value = getClause C j := Scan.get_value C j
  change [unit (slot C W j (Nat.zero_le _),false),
      unit (safeSlot C W j (Scan.get C j).value.length,true)] ++
    (scanGates C W j (Scan.get C j).value).value = _
  rw [hr,safeSlot,dif_pos h]
  simp only [scanGates,Scan.each_value,Scan.get_value,expandClause]
  congr 1
  apply congrArg ((List.finRange (getClause C j).length).bind)
  funext i
  have hi := i.isLt
  have h₁ : i.val ≤ W := by omega
  have h₂ : i.val+1 ≤ W := by omega
  simp only [safeSlot,dif_pos h₁,dif_pos h₂]
  rfl

theorem scanClause_visits (C : WideCNF α) (W : ℕ) (j : Fin C.length)
    (h : (getClause C j).length ≤ W) :
    (scanClause C W j).visits ≤ C.length+W*(W+19)+11 := by
  unfold scanClause
  dsimp only
  have hr := Scan.get_visits C j
  have hg := scanGates_visits C W j (Scan.get C j).value
    (by simpa [getClause] using h)
  omega

theorem scanClause_length (C : WideCNF α) (W : ℕ) (j : Fin C.length)
    (h : (getClause C j).length ≤ W) :
    (scanClause C W j).value.length ≤ 3*W+2 := by
  rw [scanClause_value C W j h]
  unfold expandClause
  rw [List.length_append]
  have gates : ((List.finRange (getClause C j).length).bind (fun i =>
      emitGate (renameLit Sum.inl ((getClause C j).get i))
        (slot C W j (k:=i.val) (by omega))
        (slot C W j (k:=i.val+1) (by omega)))).length ≤
        (List.finRange (getClause C j).length).length*3 :=
    bind_length_le _ (fun _ _ => le_rfl)
  rw [List.length_finRange] at gates
  simp only [List.length_cons,List.length_nil]
  exact (Nat.add_le_add_left gates 2).trans (by omega)

def scanExpansion (C : WideCNF α) (W : ℕ) : Scan (List (Triple (α ⊕ Aux C W))) :=
  Scan.each C.length fun j => scanClause C W j

@[simp] theorem scanExpansion_value (C : WideCNF α) (W : ℕ)
    (h : ∀ j, (getClause C j).length ≤ W) :
    (scanExpansion C W).value = expand C W h := by
  simp [scanExpansion,expand,scanClause_value C W _ (h _)]

theorem scanExpansion_visits (C : WideCNF α) (W : ℕ)
    (h : ∀ j, (getClause C j).length ≤ W) :
    (scanExpansion C W).visits ≤ C.length*(C.length+W*(W+19)+11+(3*W+2)+3)+2 :=
  Scan.each_visits _ _ _ _ fun j =>
    ⟨scanClause_visits C W j (h j),scanClause_length C W j (h j)⟩

end Grid.Complexity.CookTableau
