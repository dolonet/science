import Grid.WriterRunGraphResult
import Grid.WriterRunCircuitResult
import Grid.LanguageReductions

/-! Lift the observed bounds to logarithmic workspace and identify the
exact reduction instances. The receiver is an external write-only
sink. Collecting its output for the statement is not part of the work. -/
namespace Grid.WriterRun
open Grid.Complexity.Stream Grid.CircuitRun Grid.TimeCircuit

private theorem size_two (n : ℕ) : 1 ≤ (n+2).size := Nat.size_pos.mpr (by omega)

theorem graph_logarithmic {states alphabet : ℕ} (M : LogGraph.Machine states alphabet) :
    ∃ C : ℕ, ∀ (x : List Bool) (σ : Type) (put : Put σ) (s : σ),
      Program.Within (Graph.execute M x put s) (C*(x.length+2).size) := by
  let k := 2*(states+M.factor+1+(alphabet*M.factor+2))+9
  refine ⟨214*k+1344,fun x σ put s => ?_⟩
  have he : LogGraph.logWidth x.length = (x.length+2).size := by
    rw [← BudgetVerify.binaryWidth_eq, BudgetVerify.binaryWidth, if_neg (by omega)]
    rfl
  have hw : LogGraph.Tape.wordBits M x.length ≤ k*(x.length+2).size := by
    unfold LogGraph.Tape.wordBits LogGraph.labelBits
    dsimp only [k]
    rw [he]
    have hp := size_two x.length
    have H := Nat.mul_le_mul_right (2*(states+M.factor+1)+9) hp
    simp only [one_mul] at H
    nlinarith only [H]
  apply Program.widen (Graph.execute_within M x put s)
  unfold RowBridge.adapterWidth
  have h := Nat.size_le_size (Nat.le_add_right x.length 2)
  have p := size_two x.length
  rw [Nat.add_mul]
  have hc := Nat.mul_le_mul_left 214 hw
  rw [← Nat.mul_assoc] at hc
  omega

theorem circuit_logarithmic {q a r : ℕ} {L : List Bool → Prop}
    (P : PolynomialDecider (q := q) (a := a) (r := r) L) :
    ∃ C : ℕ, ∀ (x : List Bool) (p : Bool) (σ : Type) (put : Put σ) (s : σ),
      Program.Within (Circuit.execute P x p put s) (C*(x.length+2).size) := by
  let S := alphabetSize q a
  let c := (scaleConstant S P.coefficient P.degree).size+7
  let k := 2*P.degree+2+c
  refine ⟨210*k+1322,fun x p σ put s => ?_⟩
  have h₁ := Nat.size_le_size (show x.length+1 ≤ x.length+2 by omega)
  have h₂ := size_two x.length
  have hw : capacity S P.coefficient P.degree x.length ≤ k*(x.length+2).size := by
    calc
      capacity S P.coefficient P.degree x.length = (2*P.degree+2)*(x.length+1).size+c := by
        simp [capacity,c,Nat.add_assoc]
      _ ≤ (2*P.degree+2)*(x.length+2).size+c*(x.length+2).size :=
        Nat.add_le_add (Nat.mul_le_mul_left _ h₁) (Nat.le_mul_of_pos_right _ h₂)
      _ = k*(x.length+2).size := (Nat.add_mul ..).symm
  apply Program.widen (Circuit.execute_within P x p put s)
  unfold RowBridge.adapterWidth
  have h := Nat.size_le_size (Nat.le_add_right x.length 2)
  rw [Nat.add_mul]
  have hc := Nat.mul_le_mul_left 210 hw
  rw [← Nat.mul_assoc] at hc
  dsimp only [S] at hc
  omega

open Grid.Languages in
theorem nl_scoped {L : Language} (h : InNL L) :
    ∃ q a, ∃ M : LogGraph.Machine q a, ∃ K d C : ℕ, ∀ x : List Bool,
      (∃ out, Graph.bits M x = some out ∧ out.length ≤ K*(x.length+1)^d ∧
        Physical.Direct.Row out 1 1 2 (L x)) ∧
      ∀ (σ : Type) (put : Put σ) (s : σ), Program.Within (Graph.execute M x put s) (C*(x.length+2).size) := by
  obtain ⟨q,a,M,K,d,_,hs⟩ := nl_hard h
  obtain ⟨C,hC⟩ := graph_logarithmic M
  refine ⟨q,a,M,K,d,C,fun x => ⟨?_,hC x⟩⟩
  simpa only [Graph.bits_value] using (hs x).1

open Grid.Languages in
theorem p_scoped {L : Language} (h : InP L) :
    ∃ q a r, ∃ P : PolynomialDecider (q:=q) (a:=a) (r:=r) L, ∃ K d C : ℕ, ∀ x : List Bool,
      (∃ y z, Circuit.bits P x true = some y ∧ Circuit.bits P x false = some z ∧
        y.length ≤ K*(x.length+1)^d ∧ z.length ≤ K*(x.length+1)^d ∧ ∀ k,
          Physical.Direct.Row y (k+2) 1 3 (L x) ∧ Physical.Direct.Row z 1 (k+2) 3 (L x)) ∧
      ∀ (p : Bool) (σ : Type) (put : Put σ) (s : σ),
        Program.Within (Circuit.execute P x p put s) (C*(x.length+2).size) := by
  obtain ⟨q,a,r,P,K,d,_,hs⟩ := p_hard h 0
  obtain ⟨C,hC⟩ := circuit_logarithmic P
  refine ⟨q,a,r,P,K,d,C,fun x => ⟨?_,hC x⟩⟩
  simpa only [Circuit.bits_value] using (hs x).2

end Grid.WriterRun
