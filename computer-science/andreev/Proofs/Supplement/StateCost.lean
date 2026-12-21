import StateZero
import StateLayer

namespace Andreev.RowState

open Andreev.VNP Andreev.Projection MvPolynomial

/-- Each layer reuses all previous state values. -/
theorem along_rows {I B A : Type} [Fintype B] [AddCommGroup A] [Fintype A]
    (R : Type) [Field R] (step : I → B → A) (S : Finset I) :
    ∃ (m : ℕ) (y : Fin m → MvPolynomial (I × B) R),
      m ≤ 2 + S.card * (Fintype.card A * (1 + 3 * Fintype.card B)) ∧
        Program (I × B) R y ∧
        ∀ a, ∃ i, y i = weights step (fun x b => X (x,b)) S a := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have p := ((Program.start (U := I × B) (R := R) Fin.elim0).scalar 0).scalar 1
    refine ⟨2,_,by simp,p,?_⟩
    intro a
    rw [start]
    by_cases h : 0 = a
    · exact ⟨0,by simp [h]⟩
    · exact ⟨Fin.succ 0,by simp [h]⟩
  | @insert x S hx ih =>
    obtain ⟨n,w,hn,p,old⟩ := ih
    obtain ⟨m,y,hm,py,layer⟩ := extend_layer p
      (fun a => weights step (fun i b => X (i,b)) S a) old
      (fun a b => a - step x b) (fun b => (x,b))
    refine ⟨m,y,?_,py,fun a => ?_⟩
    · rw [Finset.card_insert_of_not_mem hx, Nat.add_mul,Nat.one_mul]
      omega
    · rw [update step _ hx]
      exact layer a

theorem node_bound {q : ℕ} (hq : 1 ≤ q) (r : ℕ) :
    2 + q * (q^r * (1 + 3*q)) ≤ 6*q^(r+2) := by
  have one : 1 ≤ q^(r+2) := Nat.one_le_pow _ _ hq
  calc
    _ ≤ 2*q^(r+2) + q * (q^r * (4*q)) := by
      exact Nat.add_le_add (by omega)
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega)))
    _ = _ := by ring

/-- A circuit over any coefficient field for the full input length. -/
theorem high_circuit (K R : Type) [Field K] [Fintype K] [Field R] {k : ℕ}
    (hk : k < Fintype.card K) :
    CircuitSize (6 * Fintype.card K ^ (Fintype.card K - k - 1 + 2))
      (nisanWigderson K R k) := by
  classical
  obtain ⟨m,y,hm,py,out⟩ := along_rows R (contribution (K := K) k) Finset.univ
  obtain ⟨i,hi⟩ := out 0
  rw [Finset.card_univ,show Fintype.card (State K k) =
        Fintype.card K ^ (Fintype.card K - k - 1) by
          simp [State,Fintype.card_fun]] at hm
  exact ⟨m,y,i,hm.trans (node_bound Fintype.card_pos _),py,
    hi.trans (nisanWigderson_state R hk)⟩

#print axioms Andreev.RowState.along_rows
#print axioms Andreev.RowState.node_bound
#print axioms Andreev.RowState.high_circuit

end Andreev.RowState
