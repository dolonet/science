import ReadSteps

namespace Andreev.Bit

open Andreev.Projection

theorem code_append (a b : List Op) : code (a ++ b) = code a ++ code b := by
  induction a with
  | nil => rfl
  | cons op a ih =>
    change encodeOp op ++ code (a ++ b) = (encodeOp op ++ code a) ++ code b
    rw [ih, List.append_assoc]

private theorem bind_length_le {α β : Type} (xs : List α) (g : α → List β) (m : ℕ)
    (h : ∀ a ∈ xs, (g a).length ≤ m) : (xs.bind g).length ≤ xs.length * m := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have ha := h a (by simp)
    have ht := ih (fun b hb => h b (by simp [hb]))
    change (g a ++ xs.bind g).length ≤ (xs.length + 1) * m
    rw [List.length_append, Nat.add_mul, Nat.one_mul]
    omega

private theorem code_adds_length (bs : List Bool) :
    (code (bs.map Op.add)).length = bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    change (([if b then Token.inc else Token.nop] : List Token) ++
      code (bs.map Op.add)).length = bs.length + 1
    simp [ih, Nat.add_comm]

private theorem code_initial_length (n : ℕ) :
    (code (List.replicate n (.add true))).length = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (Token.inc :: code (List.replicate n (.add true))).length = n + 1
    simp [ih]

private theorem table_length_le (xs : List ℕ) (m : ℕ) (h : ∀ a ∈ xs, a + 1 ≤ m) :
    (encodeOp (.table xs)).length ≤ xs.length * m + 2 := by
  have hb : (xs.bind entry).length ≤ xs.length * m :=
    bind_length_le xs entry m (by simpa [entry] using h)
  simp only [encodeOp, List.length_cons, List.length_append, List.length_singleton, List.length_nil]
  omega

variable {K : Type} [Field K] {q k : ℕ}

private theorem transitions_bound (e : Fin q ≃ K) (x : K) :
    (encodeOp (.table (transitions e x))).length ≤ q * q * q + 2 := by
  have h : ∀ a ∈ transitions e x, a + 1 ≤ q := by
    intro a ha
    unfold transitions at ha
    obtain ⟨i, rfl⟩ := (List.mem_ofFn _ _).mp ha
    exact Nat.succ_le_of_lt (Fin.isLt _)
  simpa [transitions] using table_length_le (transitions e x) q h

private theorem step_length_le (e : Fin q ≃ K) (x a : K) :
    (code (stepOps e x a)).length ≤ q * q + (q * q * q + 2) := by
  have hmul := Nat.mul_le_mul_left q (Nat.le_of_lt (e.symm a).isLt)
  have hd : (digits q (e.symm a).val).length = q * q := by
    simp [digits]
    omega
  rw [stepOps, code_append, List.length_append, code_adds_length, hd]
  change q * q + (encodeOp (.table (transitions e x)) ++ []).length ≤ _
  rw [List.append_nil]
  exact Nat.add_le_add_left (transitions_bound e x) (q * q)

private theorem code_bind {α : Type} (xs : List α) (g : α → List Op) :
    code (xs.bind g) = xs.bind (fun a => code (g a)) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change code (g a ++ xs.bind g) = code (g a) ++ xs.bind (fun a => code (g a))
    rw [code_append, ih]

private theorem final_length_le (e : Fin q ≃ K) (y : K → Bool) :
    (code [.table (List.ofFn (fun i => (y (e i)).toNat)), .emit]).length ≤ q * 2 + 3 := by
  let xs := List.ofFn (fun i : Fin q => (y (e i)).toNat)
  have ht : (encodeOp (.table xs)).length ≤ q * 2 + 2 := by
    have hh := table_length_le xs 2 (by
      intro a ha
      obtain ⟨i, hi⟩ := (List.mem_ofFn _ _).mp ha
      rw [← hi]
      change (y (e i)).toNat + 1 ≤ 2
      cases y (e i) <;> decide)
    simpa [xs] using hh
  change (encodeOp (.table xs) ++ [Token.emit]).length ≤ q * 2 + 3
  simp only [List.length_append, List.length_singleton, List.length_nil]
  omega

theorem row_length (e : Fin q ≃ K) (x : K) (y : K → Bool)
    (f : BoundedPolynomial K k) (hk : k < q) :
    (code (rowOps e x y f)).length ≤ 12 * (q+1)^4 := by
  have hs : ((List.finRange (k + 1)).reverse.bind
      (fun i => code (stepOps e x (f.val.coeff i.val)))).length ≤
      q * (q * q + (q * q * q + 2)) := by
    apply (bind_length_le _ _ _ (fun i _ => step_length_le e x (f.val.coeff i.val))).trans
    simp only [List.length_reverse, List.length_finRange]
    exact Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hk)
  rw [rowOps, code_append, code_append, List.length_append, List.length_append,
    code_initial_length, code_bind]
  have hf := final_length_le e y
  calc
    _ ≤ q + q * (q * q + (q * q * q + 2)) + (q * 2 + 3) := by omega
    _ ≤ 12 * (q+1)^4 := by
      have h : 12 * (q+1)^4 =
          q + q * (q * q + (q * q * q + 2)) + (q * 2 + 3) +
          (11 * q^4 + 47 * q^3 + 72 * q^2 + 43 * q + 9) := by ring
      rw [h]
      exact Nat.le_add_right _ _

#print axioms code_append
#print axioms row_length

end Andreev.Bit
