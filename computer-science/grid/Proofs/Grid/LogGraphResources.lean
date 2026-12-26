import Grid.LogGraphCoding
import Grid.Estimates

/-! Polynomial configuration and record counts, and an explicit logarithmic
width for a vertex label. These bounds are on the configuration encoding
and on the abstract record generator. -/
namespace Grid.LogGraph
open Finset
variable {states alphabet n : ℕ}

theorem logWidth_upper (n : ℕ) : 2^logWidth n ≤ 2*(n+2) := by
  have hn : n+2 ≠ 0 := by omega
  have h : 2^(n+2).log2 ≤ n+2 := (Nat.le_log2 hn).mp le_rfl
  rw [logWidth,pow_succ']
  exact Nat.mul_le_mul_left 2 h

theorem input_lt_width (n : ℕ) : n+2 < 2^logWidth n :=
  (Nat.log2_lt (by omega : n+2 ≠ 0)).mp (Nat.lt_succ_self _)

theorem logWidth_le_input (n : ℕ) : logWidth n ≤ n+2 :=
  (Estimates.twoPow (n+2).log2).trans ((Nat.le_log2 (by omega : n+2 ≠ 0)).mp le_rfl)

theorem workSize_bound (M : Machine states alphabet) (n : ℕ) :
    workSize M n ≤ M.factor*(n+2) :=
  Nat.mul_le_mul_left _ (logWidth_le_input n)

theorem workSize_covers_affine {c d n : ℕ} :
    c*(n+2).log2+d ≤ (c+d)*logWidth n := by
  rw [logWidth, Nat.add_mul, Nat.mul_add]
  have h : d ≤ d*((n+2).log2+1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  omega

private theorem alphabet_count_le (M : Machine states alphabet) (n : ℕ) :
    alphabet^workSize M n ≤ (2^logWidth n)^(alphabet*M.factor) := by
  have ha : alphabet ≤ 2^alphabet := (Nat.le_succ _).trans (Estimates.twoPow _)
  calc
    _ ≤ (2^alphabet)^workSize M n := Nat.pow_le_pow_left ha _
    _ = _ := by
      rw [← pow_mul,← pow_mul,workSize]
      congr 1
      ring

def vertexBound (M : Machine states alphabet) (n : ℕ) :=
  states*(M.factor*(n+2)^2*(2*(n+2))^(alphabet*M.factor))+1

theorem polynomial_vertices (M : Machine states alphabet) (n : ℕ) :
    vertexCount M n ≤ vertexBound M n := by
  unfold vertexCount vertexBound configCount
  apply Nat.add_le_add_right
  apply Nat.mul_le_mul_left
  have hα := (alphabet_count_le M n).trans
    (Nat.pow_le_pow_left (logWidth_upper n) (alphabet*M.factor))
  calc
    _ ≤ (n+2)*((M.factor*(n+2))*(2*(n+2))^(alphabet*M.factor)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (workSize_bound M n) hα)
    _ = _ := by ring

/-- At fixed machine, this many bits suffice for any graph label. -/
def labelBits (M : Machine states alphabet) (n : ℕ) :=
  states+M.factor+1+(alphabet*M.factor+2)*logWidth n

theorem labels_fit (M : Machine states alphabet) (n : ℕ) :
    vertexCount M n ≤ 2^labelBits M n := by
  let L := logWidth n
  let C := M.factor
  let P := states+C+(alphabet*C+2)*L
  have hn := (input_lt_width n).le
  have hq : states ≤ 2^states := (Nat.le_succ _).trans (Estimates.twoPow _)
  have hc : C ≤ 2^C := (Nat.le_succ _).trans (Estimates.twoPow _)
  have hS : workSize M n ≤ 2^C*2^L :=
    (workSize_bound M n).trans (Nat.mul_le_mul hc hn)
  have hA : alphabet^workSize M n ≤ (2:ℕ)^(L*(alphabet*C)) := by
    refine (alphabet_count_le M n).trans_eq ?_
    rw [← pow_mul]
  have hconf : configCount M n ≤ 2^P := calc
    _ ≤ (2^states)*(2^L*((2^C*2^L)*2^(L*(alphabet*C)))) :=
      Nat.mul_le_mul hq (Nat.mul_le_mul hn (Nat.mul_le_mul hS hA))
    _ = _ := by
      simp only [← pow_add,P]
      congr 1
      ring
  change configCount M n+1 ≤ 2^(states+C+1+(alphabet*C+2)*L)
  have he : states+C+1+(alphabet*C+2)*L = P+1 := by dsimp [P]; ring
  rw [he,pow_succ,Nat.mul_comm (2^P) 2,two_mul]
  exact Nat.add_le_add hconf (Nat.one_le_pow _ 2 (by decide))

theorem label_word (M : Machine states alphabet) (n : ℕ) (v : Fin (vertexCount M n)) :
    v.val < 2^labelBits M n := v.isLt.trans_le (labels_fit M n)

private theorem pairs_length {α β : Type} (L : List α) (R : List β) :
    (L.bind (fun a => R.map (fun b => (a,b)))).length = L.length * R.length := by
  induction L with
  | nil => simp
  | cons a L ih =>
      change ((R.map (fun b => (a,b))) ++ (L.bind (fun a => R.map (fun b => (a,b))))).length =
        (L.length+1)*R.length
      rw [List.length_append,List.length_map,ih,Nat.succ_mul,Nat.add_comm]

theorem orderedPairs_length (n : ℕ) : (orderedPairs n).length = n*n := by
  unfold orderedPairs
  rw [pairs_length,List.length_finRange]

theorem graph_records_bound (M : Machine states alphabet) (x : Fin n → Bool) :
    (graphRecords M x).length ≤ (vertexBound M n)^2 := by
  apply le_trans (List.length_filter_le _ _)
  rw [orderedPairs_length]
  simpa only [pow_two] using Nat.mul_le_mul (polynomial_vertices M n) (polynomial_vertices M n)

theorem reduction_record_bound (M : Machine states alphabet) (x : Fin n → Bool) :
    vertexCount M n+(graphRecords M x).length+4 ≤
      vertexBound M n+(vertexBound M n)^2+4 :=
  Nat.add_le_add_right (Nat.add_le_add (polynomial_vertices M n) (graph_records_bound M x)) _

end Grid.LogGraph
