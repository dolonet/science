import CellFactor

namespace Andreev.Cuts

open Andreev.Projection

private theorem volume_sum {K X : Type} [Fintype X] (S : Finset K)
    (f : K → X →₀ ℕ) : volume (∑ i ∈ S, f i) = ∑ i ∈ S, volume (f i) := by
  simp only [volume, Finsupp.finset_sum_apply]
  exact Finset.sum_comm

private theorem volume_single {X : Type} [Fintype X] (x : X) :
    volume (Finsupp.single x 1) = 1 := by
  classical
  simp [volume, Finsupp.single_apply]

theorem volume_amount {K F X : Type} [Field F] [Fintype X]
    (S : Finset K) (f : K → Factor F X) :
    volume (amount S f) = (S.filter fun i => (f i).isRight).card := by
  classical
  rw [amount, volume_sum]
  calc
    (∑ i ∈ S, volume (power (f i))) = ∑ i ∈ S, if (f i).isRight then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      cases f i <;> simp [power, volume_single, volume]
    _ = _ := Finset.sum_boole (fun i => (f i).isRight) S

theorem volume_partial {V L : Type} [Fintype V] [Fintype L] (I : Finset V) (a : V → L) :
    volume (∑ i ∈ I, Finsupp.single (i, a i) 1) = I.card := by
  simp [volume_sum, volume_single]

theorem volume_input {V L : Type} [Fintype V] [Fintype L] (a : V → L) :
    volume (inputExponent a) = Fintype.card V := by
  simpa only [inputExponent, Finset.card_univ] using volume_partial Finset.univ a

#print axioms Andreev.Cuts.volume_amount
#print axioms Andreev.Cuts.volume_partial
#print axioms Andreev.Cuts.volume_input

end Andreev.Cuts
