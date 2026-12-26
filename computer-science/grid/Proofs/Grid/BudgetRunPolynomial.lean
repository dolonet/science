import Grid.CookBitFinal
import Grid.CookBitSignedRunPolynomial

/-! Polynomial closure for the matching reduction and the row verifier.
Constants and exponents can depend on the fixed source machine. -/
namespace Grid.BudgetRun
open Pipeline.Binary Complexity.CookTableau

def HasBound (f : ℕ → ℕ → ℕ) : Prop :=
  ∃ K d : ℕ, ∀ n T, f n T ≤ K*(n+T+1)^d

theorem bound_const (c : ℕ) : HasBound (fun _ _ => c) :=
  ⟨c,0,fun _ _ => by simp⟩

theorem bound_first : HasBound (fun n _ => n) :=
  ⟨1,1,fun n t => by simp; omega⟩

theorem bound_second : HasBound (fun _ t => t) :=
  ⟨1,1,fun n t => by simp; omega⟩

theorem bound_of_le {f g : ℕ → ℕ → ℕ} (h : ∀ n T, f n T ≤ g n T) (hg : HasBound g) :
    HasBound f := by
  obtain ⟨K,d,hg⟩ := hg
  exact ⟨K,d,fun n T => (h n T).trans (hg n T)⟩

theorem bound_add {f g : ℕ → ℕ → ℕ} (hf : HasBound f) (hg : HasBound g) :
    HasBound (fun n t => f n t+g n t) := by
  obtain ⟨a,i,ha⟩ := hf
  obtain ⟨b,j,hb⟩ := hg
  refine ⟨a+b,max i j,fun n t => ?_⟩
  have hp : 1 ≤ n+t+1 := by omega
  rw [Nat.add_mul]
  exact Nat.add_le_add
    ((ha n t).trans (Nat.mul_le_mul_left a (Nat.pow_le_pow_right hp (le_max_left ..))))
    ((hb n t).trans (Nat.mul_le_mul_left b (Nat.pow_le_pow_right hp (le_max_right ..))))

theorem bound_mul {f g : ℕ → ℕ → ℕ} (hf : HasBound f) (hg : HasBound g) :
    HasBound (fun n t => f n t*g n t) := by
  obtain ⟨a,i,ha⟩ := hf
  obtain ⟨b,j,hb⟩ := hg
  refine ⟨a*b,i+j,fun n t => ?_⟩
  rw [Nat.pow_add]
  exact (Nat.mul_le_mul (ha n t) (hb n t)).trans_eq (by ac_rfl)

theorem bound_pow {f : ℕ → ℕ → ℕ} (d : ℕ) (hf : HasBound f) :
    HasBound (fun n t => (f n t)^d) := by
  obtain ⟨K,e,h⟩ := hf
  refine ⟨K^d,e*d,fun n T => ?_⟩
  rw [Nat.pow_mul,← Nat.mul_pow]
  exact Nat.pow_le_pow_left (h n T) d

theorem bound_comp {f : ℕ → ℕ} {g : ℕ → ℕ → ℕ}
    (hf : HasBound (fun n _ => f n)) (hg : HasBound g) : HasBound (fun n T => f (g n T)) := by
  obtain ⟨A,i,ha⟩ := hf
  obtain ⟨B,j,hb⟩ := hg
  refine ⟨A*(B+1)^i,j*i,fun n T => ?_⟩
  have hg1 : g n T+1 ≤ (B+1)*(n+T+1)^j := by
    rw [Nat.add_mul,one_mul]
    exact Nat.add_le_add (hb n T) (Nat.one_le_pow _ _ (by omega))
  calc
    _ ≤ A*(g n T+0+1)^i := ha (g n T) 0
    _ ≤ A*((B+1)*(n+T+1)^j)^i := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by simpa only [Nat.add_zero] using hg1) _)
    _ = _ := by rw [Nat.mul_pow,← Nat.pow_mul,Nat.mul_assoc]

theorem signed_cap_le_charge (q a r n T : ℕ) :
    signedSourceCap q a r n T ≤ signedPackedSourceCharge q a r n T := by
  let U := signedSourceCap q a r n T
  change U ≤ compileWordCharge q a r n T+signedPrepareCharge U+signedStreamCharge (U+6) U (2*U)+2*U*signedPackedExtra U
  have hh : U ≤ signedHeaderCharge U := by
    unfold signedHeaderCharge
    exact (show U ≤ 60*U by omega).trans
      ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))
  have hp : signedHeaderCharge U ≤ signedPrepareCharge U := by
    unfold signedPrepareCharge
    exact ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _)
  exact (hh.trans hp).trans (((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _))

theorem compile_word_le_charge (q a r n T : ℕ) :
    compileWordCharge q a r n T ≤ signedPackedSourceCharge q a r n T := by
  unfold signedPackedSourceCharge signedSourceCharge
  dsimp only
  exact ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _)

private theorem sizes_le_cap (q a r n T : ℕ) :
    let v := r+a
    let B := band n T
    let W := maxWidth q a v B
    let N := tableauBound q a v T B
    let V := baseVariables q a v T B+N*(W+1)
    N*(3*W+2) ≤ signedSourceCap q a r n T ∧ V ≤ signedSourceCap q a r n T := by
  let v := r+a
  let B := band n T
  let W := maxWidth q a v B
  let N := tableauBound q a v T B
  let K := N*(3*W+2)
  let V := baseVariables q a v T B+N*(W+1)
  change K ≤ K+V+clauseWordCap q a r n T+8 ∧ V ≤ K+V+clauseWordCap q a r n T+8
  exact ⟨((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _),
    ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _)⟩

theorem compile_input_bound (q a r : ℕ) : HasBound (compileInputCharge q a r) := by
  let A := signedPackedSourceCharge q a r
  have hA : HasBound A := signedPackedSourceCharge_polynomial q a r
  have hc : HasBound (fun n T => signedSourceCap q a r n T) :=
    bound_of_le (signed_cap_le_charge q a r) hA
  have hw : HasBound (compileWordCharge q a r) :=
    bound_of_le (compile_word_le_charge q a r) hA
  refine bound_of_le (g:=fun n T => compileWordCharge q a r n T+
    (signedSourceCap q a r n T*(27*(signedSourceCap q a r n T+1)+52)+2)) ?_
    (bound_add hw (bound_add (bound_mul hc
      (bound_add (bound_mul (bound_const 27) (bound_add hc (bound_const 1))) (bound_const 52))) (bound_const 2)))
  intro n T
  unfold compileInputCharge
  dsimp only
  have H := sizes_le_cap q a r n T
  exact Nat.add_le_add_left (Nat.add_le_add_right
    (Nat.mul_le_mul H.1 (Nat.add_le_add_right (Nat.mul_le_mul_left 27 (Nat.add_le_add_right H.2 1)) 52)) 2) _

def streamInputCap (q a r n T : ℕ) : ℕ :=
  let v := r+a
  let B := band n T
  let W := maxWidth q a v B
  let N := tableauBound q a v T B
  let V := baseVariables q a v T B+N*(W+1)
  Pipeline.matchingInputBound (N*(3*W+2)) V

theorem stream_input_bound (q a r : ℕ) : HasBound (streamInputCap q a r) := by
  have ha : HasBound (fun n T => signedSourceCap q a r n T) :=
    bound_of_le (signed_cap_le_charge q a r) (signedPackedSourceCharge_polynomial q a r)
  refine bound_of_le (g:=fun n T => 2*(signedSourceCap q a r n T*(3*(signedSourceCap q a r n T+3)))) ?_
    (bound_mul (bound_const 2) (bound_mul ha (bound_mul (bound_const 3) (bound_add ha (bound_const 3)))))
  intro n T
  unfold streamInputCap Pipeline.matchingInputBound
  dsimp only
  have H := sizes_le_cap q a r n T
  exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul H.1
    (Nat.mul_le_mul_left 3 (Nat.add_le_add_right H.2 3)))

end Grid.BudgetRun
