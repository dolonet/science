import HCVerifierGrid
import Compiler

open scoped BigOperators

namespace Andreev.Modular

open DG285.HCVerifier Andreev.Network

private def prefixCount {n : ℕ} (x : Finset (Fin n)) (t : ℕ) : ℕ :=
  (x.filter (fun i => i.val < t)).card

private theorem prefixCount_step {n : ℕ} (x : Finset (Fin n)) (i : Fin n) :
    prefixCount x (i.val + 1) = prefixCount x i.val + if i ∈ x then 1 else 0 := by
  by_cases h : i ∈ x
  · have eq : x.filter (fun j => j.val < i.val + 1) =
        insert i (x.filter (fun j => j.val < i.val)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_insert]
      by_cases hj : j = i
      · subst j
        simp [h]
      · have hv : j.val ≠ i.val := fun hv => hj (Fin.ext hv)
        simp only [hj, false_or]
        exact and_congr_right (fun _ => ⟨fun hlt =>
          Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hlt) hv, fun hlt => by omega⟩)
    have hn : i ∉ x.filter (fun j => j.val < i.val) := by simp
    simp [prefixCount, h, eq, Finset.card_insert_of_not_mem hn]
  · have eq : x.filter (fun j => j.val < i.val + 1) =
        x.filter (fun j => j.val < i.val) := by
      ext j
      simp only [Finset.mem_filter]
      by_cases hj : j = i
      · subst j
        simp [h]
      · have hv : j.val ≠ i.val := fun hv => hj (Fin.ext hv)
        exact and_congr_right (fun _ => ⟨fun hlt =>
          Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hlt) hv, fun hlt => by omega⟩)
    simp [prefixCount, h, eq]

private def threshold {n : ℕ} : Register n → ℕ
  | none => 0
  | some k => k.val + 1

private def prev {n : ℕ} (k : Fin n) : Register n :=
  if k.val = 0 then none else some ⟨k.val - 1, by have := k.isLt; omega⟩

private theorem threshold_prev {n : ℕ} (k : Fin n) : threshold (prev k) = k.val := by
  unfold prev
  split <;> simp only [threshold] <;> omega

private def step {n : ℕ} (i : Fin n) : Register n → Formula (Wire n)
  | none => .ref (.inr none)
  | some k => .or (.ref (.inr (some k)))
      (.and (.ref (.inl (i, i))) (.ref (.inr (prev k))))

private def layers {n : ℕ} (out : Fin n) : Layered n where
  steps := n
  initial r := .const (decide (threshold r = 0))
  layer := step
  finish := .ref (.inr (some out))

private def rowBits {n : ℕ} (x : Finset (Fin n)) : Input n :=
  fun a => decide (a.1 ∈ x)

private theorem state_correct {n : ℕ} (out : Fin n) (x : Finset (Fin n)) :
    ∀ t (ht : t ≤ n) r,
      (layers out).state (rowBits x) t ht r = true ↔ threshold r ≤ prefixCount x t := by
  intro t
  induction t with
  | zero =>
    intro _ht r
    simp [Layered.state, layers, Formula.eval, prefixCount]
  | succ t ih =>
    intro ht r
    have ht' : t ≤ n := by omega
    let i : Fin n := ⟨t, by omega⟩
    have hc := prefixCount_step x i
    change prefixCount x (t + 1) = prefixCount x t + if i ∈ x then 1 else 0 at hc
    rw [Layered.state]
    cases r with
    | none =>
      change (layers out).state (rowBits x) t ht' none = true ↔ _
      rw [ih ht']
      simp [threshold]
    | some k =>
      change ((layers out).state (rowBits x) t ht' (some k) ||
        (decide (i ∈ x) && (layers out).state (rowBits x) t ht' (prev k))) = true ↔ _
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, ih ht']
      rw [threshold_prev, hc]
      by_cases h : i ∈ x
      · rw [if_pos h]
        simp only [h, true_and, threshold]
        omega
      · rw [if_neg h]
        simp [h]

private theorem layers_correct {n : ℕ} (out : Fin n) (x : Finset (Fin n)) :
    (layers out).eval (rowBits x) = true ↔ out.val < x.card := by
  change (layers out).state (rowBits x) n (Nat.le_refl n) (some out) = true ↔ _
  rw [state_correct out x n (Nat.le_refl n)]
  have heq : x.filter (fun i => i.val < n) = x := Finset.filter_true_of_mem (fun i _ => i.isLt)
  simp [threshold, prefixCount, heq, Nat.succ_le_iff]

private theorem layers_gates {n : ℕ} (out : Fin n) :
    (layers out).gates ≤ 2 * n * (n + 1) + (n + 1) := by
  have hstep (i : Fin n) (r : Register n) : (step i r).gates ≤ 2 := by
    cases r <;> simp [step, Formula.gates]
  have hsum : (∑ i : Fin n, ∑ r : Register n, (step i r).gates) ≤ n * ((n + 1) * 2) := by
    calc
      _ ≤ ∑ _i : Fin n, ∑ _r : Register n, 2 :=
        Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun r _ => hstep i r))
      _ = _ := by simp
  change (∑ _r : Register n, 1) + (∑ i : Fin n, ∑ r : Register n, (step i r).gates) + 0 ≤ _
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_option, Fintype.card_fin,
    nsmul_eq_mul, Nat.mul_one, Nat.add_zero]
  rw [show 2 * n * (n + 1) + (n + 1) = n + 1 + n * ((n + 1) * 2) by ring]
  simpa using Nat.add_le_add_left hsum (n + 1)

/-- A quadratic-size circuit for strict majority of the row bits. -/
theorem majority_circuit (m : ℕ) :
    let n := 2*m+1
    ∃ (s : ℕ) (c : RawCircuit (n*n) s), s ≤ 16*n^2 ∧
      ∀ x : Finset (Fin n), c.accepted (fun j => decide ((finProdFinEquiv.symm j).1 ∈ x)) ↔ m < x.card := by
  let n := 2*m+1
  let out : Fin n := ⟨m, by dsimp [n]; omega⟩
  obtain ⟨s, grid, hs, hgrid⟩ := compile_layered (layers out)
  refine ⟨s, forgetColumn grid, ?_, ?_⟩
  · rw [hs]
    have hn : 0 < n := by dsimp [n]; omega
    have hnn := Nat.le_mul_of_pos_right n hn
    have hg := layers_gates out
    nlinarith
  · intro x
    rw [forgetColumn_accepted, hgrid]
    let b := rowBits x
    have hb (a : Fin n × Fin n) :
        decide ((finProdFinEquiv.symm (finProdFinEquiv a)).1 ∈ x) = b a := by
      simp [b, rowBits]
    change (layers out).eval (fun a => decide ((finProdFinEquiv.symm (finProdFinEquiv a)).1 ∈ x)) =
      true ↔ m < x.card
    rw [funext hb]
    exact layers_correct out x

#print axioms Andreev.Modular.majority_circuit

end Andreev.Modular
