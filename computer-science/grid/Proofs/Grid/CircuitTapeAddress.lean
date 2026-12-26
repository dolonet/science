import Grid.CircuitTapeArith
import Grid.TimeCircuitRegister

/-! The mixed-radix decoder splits a tagged gate index and then divides
by the three body radices. Its arithmetic uses only bounded operands
and the reusable dividend, quotient and remainder registers. -/
namespace Grid.TimeCircuit
open Grid.CircuitTape

def splitProduct {u v : ℕ} (i : Fin (u*v)) : Fin u × Fin v :=
  if hv : 0 < v then
    let a := divideLoop v i.val i.val 0
    have h := divide_exact i.val v hv
    (⟨a.1, by dsimp only [a]; rw [h]; exact i.divNat.isLt⟩,
      ⟨a.2, by dsimp only [a]; rw [h]; exact i.modNat.isLt⟩)
  else
    False.elim (by
      have hz : v = 0 := by omega
      have hi := i.isLt
      simp [hz] at hi)

theorem splitProduct_spec {u v : ℕ} (i : Fin (u*v)) :
    splitProduct i = (finProdFinEquiv : Fin u × Fin v ≃ _).symm i := by
  have hv : 0 < v := by
    by_contra h
    have hz : v = 0 := by omega
    have hi := i.isLt
    simp [hz] at hi
  rw [splitProduct, dif_pos hv]
  have h := divide_exact i.val v hv
  change (⟨(divideLoop v i.val i.val 0).1, _⟩, ⟨(divideLoop v i.val i.val 0).2, _⟩) =
    (i.divNat, i.modNat)
  exact Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))

theorem splitProduct_words {u v U : ℕ} (i : Fin (u*v)) (hi : i.val ≤ U) (hv : v ≤ U)
    (j : ℕ) (hj : j ≤ i.val) :
    (splitProduct i).1.val.size ≤ U.size ∧ (splitProduct i).2.val.size ≤ U.size ∧
      (divideLoop v j i.val 0).1.size ≤ U.size ∧ (divideLoop v j i.val 0).2.size ≤ U.size := by
  have hv0 : 0 < v := by
    by_contra h
    have hz : v = 0 := by omega
    have hi' := i.isLt
    simp [hz] at hi'
  have h := division_registers hv0 (by simpa using hi : 0*v+i.val ≤ U) hv
  obtain ⟨hl, hr⟩ := h.2.2.2 i.val le_rfl
  rw [splitProduct, dif_pos hv0]
  exact ⟨hl, hr, h.2.2.2 j hj⟩

def splitBody {S B T : ℕ} (i : Fin (bodySize S B T)) : Body S B T :=
  let (t,rest) := splitProduct (u := T+1) (v := B*(S*slots S)) i
  let (p,rest) := splitProduct (u := B) (v := S*slots S) rest
  let (a,k) := splitProduct (u := S) (v := slots S) rest
  (t,p,a,k)

theorem splitBody_spec {S B T : ℕ} (i : Fin (bodySize S B T)) :
    splitBody i = (bodyIndex S B T).symm i := by
  simp only [splitBody, splitProduct_spec]
  rfl

def splitAddress {S B T : ℕ} (i : Fin (gateCount S B T)) : Address S B T :=
  match (finSumFinEquiv : Fin 2 ⊕ Fin _ ≃ _).symm i with
  | .inl b => .inl (finTwoEquiv b)
  | .inr j =>
    match (finSumFinEquiv : Fin (bodySize S B T) ⊕ Fin _ ≃ _).symm j with
    | .inl k => .inr (.inl (splitBody k))
    | .inr k => .inr (.inr k)

theorem splitAddress_spec {S B T : ℕ} (i : Fin (gateCount S B T)) :
    splitAddress i = (addrIndex S B T).symm i := by
  apply (addrIndex S B T).injective
  rw [Equiv.apply_symm_apply]
  simp only [splitAddress, splitBody_spec]
  let outer : Fin 2 ⊕ Fin _ ≃ Fin (gateCount S B T) := finSumFinEquiv
  cases h : outer.symm i with
  | inl b =>
    have hb : outer (Sum.inl b) = i := by rw [← h, Equiv.apply_symm_apply]
    simpa [addrIndex, outer] using hb
  | inr j =>
    have hj : outer (Sum.inr j) = i := by rw [← h, Equiv.apply_symm_apply]
    let inner : Fin (bodySize S B T) ⊕ Fin (B*S+1) ≃ _ := finSumFinEquiv
    cases h' : inner.symm j with
    | inl x =>
      have hx : inner (Sum.inl x) = j := by rw [← h', Equiv.apply_symm_apply]
      simpa [addrIndex, outer, inner, ← hx] using hj
    | inr x =>
      have hx : inner (Sum.inr x) = j := by rw [← h', Equiv.apply_symm_apply]
      simpa [addrIndex, outer, inner, ← hx] using hj

theorem finite_split_words {S B T : ℕ} (hS : 0 < S) (hB : 0 < B)
    (i : Fin (gateCount S B T)) :
    (addressRegisters (splitAddress i)).length ≤ 4 ∧
    ∀ x ∈ addressRegisters (splitAddress i), x.size ≤ (gateCount S B T).size := by
  exact address_registers_bound hS hB _

/-- All radices, row/clock fields, and externally visible addresses are
bounded by the size of the circuit, before the signed coding margin. -/
theorem layout_words {S B T : ℕ} (hS : 0 < S) (hB : 0 < B) :
    let m := gateCount S B T
    ∀ x ∈ [S, B, T, T+1, B*S, B*S+1, slots S, S*slots S,
      B*(S*slots S), bodySize S B T, m, m+2, m+3, m+4],
      x ≤ m+4 := by
  have hs : 0 < slots S := by unfold slots; omega
  have h₁ : S ≤ S * slots S := Nat.le_mul_of_pos_right _ hs
  have h₂ : slots S ≤ S * slots S := Nat.le_mul_of_pos_left _ hS
  have h₃ : S*slots S ≤ B*(S*slots S) := Nat.le_mul_of_pos_left _ hB
  have h₄ : B ≤ B*(S*slots S) := Nat.le_mul_of_pos_right _ (Nat.mul_pos hS hs)
  have h₅ : B*(S*slots S) ≤ (T+1)*(B*(S*slots S)) :=
    Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have h₆ : T+1 ≤ (T+1)*(B*(S*slots S)) :=
    Nat.le_mul_of_pos_right _ (Nat.mul_pos hB (Nat.mul_pos hS hs))
  let m := gateCount S B T
  have H : bodySize S B T ≤ m+4 :=
    (Nat.le_add_right _ _).trans ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))
  have J : B*S+1 ≤ m+4 :=
    (Nat.le_add_left _ _).trans ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))
  change ∀ x ∈ [S, B, T, T+1, B*S, B*S+1, slots S, S*slots S,
    B*(S*slots S), bodySize S B T, m, m+2,m+3,m+4], x ≤ m+4
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  intro x hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h₁.trans (h₃.trans (h₅.trans H))
  · exact h₄.trans (h₅.trans H)
  · exact (Nat.le_succ _).trans (h₆.trans H)
  · exact h₆.trans H
  · exact (Nat.le_succ (B*S)).trans J
  · exact J
  · exact h₂.trans (h₃.trans (h₅.trans H))
  · exact h₃.trans (h₅.trans H)
  · exact h₅.trans H
  · exact H
  · omega
  · omega
  · omega
  · rfl

end Grid.TimeCircuit
