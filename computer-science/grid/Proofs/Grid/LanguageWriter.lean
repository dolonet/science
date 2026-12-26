import Grid.LanguageClock
import Grid.RegLocalFrame

/-! Output length of the two logspace writers. The source machine
is fixed, the input string varies. -/
namespace Grid.Languages
open Complexity.CookTableau BudgetRun
open TimeCircuit (clock)
variable {q a : ℕ} {L : Language}

open RowBridge TimeCircuit

theorem poly_output {f g h : ℕ → ℕ → ℕ} (hf : HasBound f) (hg : HasBound g)
    (hh : HasBound h) : HasBound (fun n t => outputBound (f n t) (g n t) (h n t)) := by
  have two := bound_const 2
  have head := bound_add (bound_add (bound_add (bound_mul two hf)
    (bound_mul (bound_const 4) hh)) hg) (bound_const 10)
  have tail := bound_mul (bound_mul two hh) (bound_add (bound_const 3)
    (bound_mul (bound_const 5) (bound_add (bound_mul two hg) (bound_const 11))))
  exact bound_add (bound_add head (bound_mul hf (bound_add hg (bound_const 1)))) tail

open LogGraph in
theorem graph_size (M : LogGraph.Machine q a) :
    ∃ K d : ℕ, ∀ x out, RegLocal.graphBook M x = some out → out.length ≤ K*(x.length+1)^d := by
    have u := bound_add bound_first (bound_const 2)
    have v : HasBound (fun n _ => vertexBound M n) :=
      bound_add (bound_mul (bound_const q) (bound_mul (bound_mul (bound_const M.factor)
        (bound_pow 2 u)) (bound_pow (a*M.factor) (bound_mul (bound_const 2) u)))) (bound_const 1)
    have scale := bound_add (bound_add v (bound_pow 2 v)) (bound_const 4)
    have w : HasBound (fun n _ => Tape.wordBits M n) :=
      bound_add (bound_mul (bound_const 2) (bound_add (bound_const (q+M.factor+1))
        (bound_mul (bound_const (a*M.factor+2)) (bound_of_le (fun n _ => logWidth_le_input n) u))))
        (bound_const 9)
    obtain ⟨K,d,h⟩ := poly_output (bound_add
      (bound_of_le (fun n _ => polynomial_vertices M n) v) (bound_const 3)) w
      (bound_mul (bound_const 2) scale)
    refine ⟨K,d,fun x out he => ?_⟩
    rw [RegLocal.graphBook_value] at he
    exact (graph_framed_length M x out he).trans (h x.length 0)

open CircuitRun

variable {r : ℕ}

theorem circuit_size (P : PolynomialDecider (q:=q) (a:=a) (r:=r) L) :
    ∃ K d : ℕ, ∀ x p out, RegLocal.circuitBook P x p = some out →
      out.length ≤ K*(x.length+1)^d := by
  let S := alphabetSize q a
  let c := P.coefficient
  let d := P.degree
  let m n := gateCount S (band n (clock c d n)) (clock c d n)
  have u := bound_add bound_first (bound_const 1)
  have hm : HasBound (fun n _ => m n) :=
    bound_of_le (fun n _ => (Nat.le_add_right _ _).trans (control_gate_bound S c d n))
      (bound_mul (bound_const _) (bound_pow _ u))
  have hw : HasBound (fun n _ => capacity S c d n) := by
    simp only [capacity,binarySize_spec]
    exact bound_add (bound_add (bound_mul (bound_const (2*d+2))
      (bound_of_le (fun n _ => BookTape.size_le_nat (n+1)) u))
      (bound_const (scaleConstant S c d).size)) (bound_const 7)
  obtain ⟨K,e,h⟩ := poly_output (bound_add hm (bound_const 3)) hw
    (bound_add (bound_mul (bound_const 2) hm) (bound_const 4))
  refine ⟨K,e,fun x p out he => ?_⟩
  rw [RegLocal.circuitBook_value] at he
  have hh := circuit_framed_length P x p out he
  simp only [List.length_map] at hh
  exact hh.trans (h x.length 0)

theorem circuit_words (S c d fixed : ℕ) :
    ∃ A : ℕ, ∀ n, let w := capacity S c d n
      storageBits w fixed + workspace w ≤ A*(n+1).size := by
  let b := (scaleConstant S c d).size+7
  refine ⟨154*(2*d+2)+(154*b+172+fixed),fun n => ?_⟩
  dsimp only
  rw [circuit_resident_with_adapter,capacity,binarySize_spec,binarySize_spec]
  have h : 1 ≤ (n+1).size := Nat.size_pos.mpr (by omega)
  have hh := Nat.mul_le_mul_left (154*b+172+fixed) h
  rw [Nat.mul_one] at hh
  rw [Nat.add_mul (154*(2*d+2)), Nat.mul_assoc 154 (2*d+2)]
  dsimp only [b] at *
  omega

end Grid.Languages
