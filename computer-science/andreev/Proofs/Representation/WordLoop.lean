import WordTime
import MachineLoop

namespace Andreev.Bit

open Turing Polynomial

variable {I : Type*} {A : Type}

/-- Zero remaining calls are marked by a stop symbol. Positive counts
are marked by a continue symbol. The count itself is a proof index. -/
def loopMark (stop go : A) (j : ℕ) : A := if j = 0 then stop else go

/-- Only marked words are supplied. The body must produce the next
marker on its own. The same polynomial bounds the number of calls
and every intermediate payload in terms of the initial marked word. -/
theorem WordTime.iterate (stop go : A) (distinct : stop ≠ go)
    (n : I → ℕ) (v : I → ℕ → List A) (q : Polynomial ℕ)
    (count : ∀ t, n t ≤ q.eval ((v t (n t)).length + 1))
    (size : ∀ t j, j ≤ n t → (v t j).length ≤ q.eval ((v t (n t)).length + 1))
    (body : WordTime (fun k : (t : I) × Fin (n t) => v k.1 (k.2.val + 1))
      (fun k => loopMark stop go k.2.val :: v k.1 k.2.val)) :
    WordTime (fun t => loopMark stop go (n t) :: v t (n t)) (fun t => v t 0) := by
  classical
  obtain ⟨a, fa, i, o, p, ha⟩ := body
  letI := fa a.k₁
  let c : a.Γ a.k₁ → a.Γ a.k₀ := i ∘ o.symm
  let more : a.Γ a.k₀ → Bool := fun x => decide (i.symm x = go)
  let r := p.comp q
  refine ⟨loop a c more, loop_stackFintype a c more fa, i, i,
    (q+1) * (r+r+q+C 2), ?_⟩
  intro t
  let L := q.eval ((v t (n t)).length + 1)
  let U := p.eval L + p.eval L + L + 2
  let w (j : ℕ) := loopMark stop go j :: v t j
  have ctl (j : ℕ) (hj : j ≤ n t) :
      ∃ d ≤ (j+1)*U, Nonempty (LoopRun a c more ((w j).map i)
        ((v t 0).reverse.map i) d) := by
    induction j with
    | zero =>
      have hlen : (v t 0).length ≤ L := size t 0 hj
      refine ⟨((v t 0).map i).length + 2, ?_, ?_⟩
      · rw [List.length_map, zero_add, one_mul]
        dsimp only [U]
        omega
      · rw [List.map_reverse]
        exact ⟨LoopRun.stop (x := i (loopMark stop go 0))
          (by simp [more,loopMark,distinct])⟩
    | succ j ih =>
      obtain ⟨d,hd,⟨tail⟩⟩ := ih (by omega)
      obtain ⟨len,⟨run⟩⟩ := ha ⟨t,⟨j,hj⟩⟩
      change (w j).length ≤ p.eval (v t (j+1)).length at len
      change TM2OutputsInTime a ((v t (j+1)).map i)
        (some ((w j).reverse.map o)) (p.eval (v t (j+1)).length) at run
      have transfer : ((w j).reverse.map o).reverse.map c = (w j).map i := by
        rw [List.reverse_map, List.reverse_reverse, List.map_map]
        simp [c, Function.comp_def]
      rw [← transfer] at tail
      have yes : more (i (loopMark stop go (j+1))) = true := by simp [more,loopMark]
      refine ⟨_, ?_, ⟨LoopRun.next yes run tail⟩⟩
      rw [List.length_map, List.length_reverse, Nat.succ_mul]
      have hp : p.eval (v t (j+1)).length ≤ p.eval L := poly_eval_mono p (size t _ hj)
      dsimp only [U] at *
      omega
  obtain ⟨d,hd,⟨run⟩⟩ := ctl (n t) le_rfl
  have hn : n t ≤ L := count t
  have hv : (v t 0).length ≤ L := size t 0 (Nat.zero_le _)
  have bound : d ≤ (L+1)*U := hd.trans (Nat.mul_le_mul_right _ (by omega))
  have final : (v t 0).length ≤ (L+1)*U := by
    refine le_trans (b := U) ?_ (Nat.le_mul_of_pos_left _ (by omega))
    dsimp only [U]
    omega
  simp only [List.length_cons, eval_mul, eval_add, eval_C, eval_one, r, eval_comp]
  let exec := loop_outputs a c more run
  exact ⟨final,⟨⟨exec.toEvalsTo,exec.steps_le_m.trans bound⟩⟩⟩

#print axioms loopMark
#print axioms WordTime.iterate

end Andreev.Bit
