import Grid.FixedMatchingVariables

namespace Grid.FixedMatching
open MatchCost FiniteProgram FiniteProgram.Realized
variable {α β : Type} [Data α] [Data β]

open BudgetRun ThreeMatching Complexity.ThreeSAT

def port (u : List ℕ) (k v : ℕ) :=
  ((u.get? (v/(k+1))).getD 0,v%(k+1))

def side (u : List ℕ) (k n v : ℕ) : ℕ × ℕ × ℕ :=
  if v < n then (0,port u k v)
  else if v-n < k then (1,v-n,0) else (2,v-n-k,0)

def token (u : List ℕ) (k v : ℕ) := (port u k (v/2),decide (v%2 = 1))

def mark : ((ℕ × ℕ) ⊕ (ℕ ⊕ ℕ)) → ℕ × ℕ × ℕ
  | .inl p => (0,p)
  | .inr (.inl j) => (1,j,0)
  | .inr (.inr j) => (2,j,0)

variable {m k : ℕ} (F : Formula m k) (U : List (Fin m)) (hU : U = (used F).sort (· ≤ ·))
theorem port_exact (i : Fin (portCount F)) :
    port (U.map Fin.val) k i.val = erasePort F (unpackPort F U hU i) := by
  let p : Fin (used F).card × Fin (k+1) := finProdFinEquiv.symm i
  have hp : p.1.val < U.length := by rw [hU,Finset.length_sort]; exact p.1.isLt
  have hdiv : i.val/(k+1) = p.1.val := rfl
  rw [port,hdiv,List.get?_map,List.get?_eq_get hp]
  rfl

theorem side_exact (p : Side F) :
    side (U.map Fin.val) k (portCount F) (sideEquiv F p).val = mark (eraseSide F p) := by
  rcases p with p|j|j
  · change side _ _ _ (portEquiv F p).val = (0,erasePort F p)
    rw [side,if_pos (portEquiv F p).isLt,port_exact F U hU,unpackPort_eq,Equiv.symm_apply_apply]
  · change side _ _ _ (portCount F+j.val) = (1,j.val,0)
    rw [side,if_neg (by omega),Nat.add_sub_cancel_left,if_pos j.isLt]
  · change side _ _ _ (portCount F+(k+j.val)) = (2,j.val,0)
    rw [side,if_neg (by omega),Nat.add_sub_cancel_left,if_neg (by omega),Nat.add_sub_cancel_left]

theorem token_exact (p : ThreeMatching.Token F) :
    token (U.map Fin.val) k (tokenEquiv F p).val = eraseToken F p := by
  obtain ⟨p,s⟩ := p
  have hv : (tokenEquiv F (p,s)).val = s.toNat+2*(portEquiv F p).val := by cases s <;> rfl
  have ht : (s.toNat+2*(portEquiv F p).val)/2 = (portEquiv F p).val := by
    cases s <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> omega
  rw [token,hv,ht,port_exact F U hU,unpackPort_eq,Equiv.symm_apply_apply]
  cases s <;> simp [eraseToken]

end Grid.FixedMatching
