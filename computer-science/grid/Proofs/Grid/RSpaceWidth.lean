import Grid.RSpaceAccess
import Grid.RegLocalWords

/-! Serialize exactly the live scalar words of a configuration. The
observer follows the same deterministic transition function and therefore
covers every intermediate state, including both operand phases. -/
namespace Grid.Register.RSpace
open CircuitRun BudgetRun

def stateAt (I : Input) : ℕ → Configuration → Option Configuration
  | 0,s => some s
  | j+1,s => (transition I s).bind (stateAt I j)

theorem Trace.observe {I : Input} {m w n : ℕ} {u v : Configuration} (h : Trace I m w n u v)
    (j : ℕ) (hj : j ≤ n) (s : Configuration) (hs : stateAt I j u = some s) : Within m w s := by
  induction h generalizing j with
  | here h =>
    have he : j = 0 := by omega
    subst j
    have H := Option.some.inj hs
    subst s
    exact h
  | step h he _ ih =>
    cases j with
    | zero =>
      have H := Option.some.inj hs
      subst s
      exact h
    | succ j =>
      rw [stateAt,he,Option.some_bind] at hs
      exact ih j (by omega) hs

def packed (w : ℕ) (s : Configuration) : List Bool :=
  ((live s).map (fun v => (RegLocal.word w v).val)).join

theorem packed_length (w : ℕ) (s : Configuration) : (packed w s).length = (live s).length*w := by
  unfold packed
  rw [ScanDigits.join_length_uniform, List.length_map]
  intro t ht
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp ht
  exact (RegLocal.word w a).property

theorem packed_words (w : ℕ) (s : Configuration) (m k : ℕ) (h : Within m k s) (hw : m < 2^w) :
    (packed w s).length ≤ k*w ∧
      (live s).map (fun x => (RegLocal.word w x).value) = live s := by
  refine ⟨by rw [packed_length]; exact Nat.mul_le_mul_right _ h.1,?_⟩
  conv_rhs => rw [← List.map_id (live s)]
  apply List.map_congr
  intro a ha
  exact RegLocal.word_value ((h.2 a ha).trans_lt hw)

theorem pow_wordWidth (A d n : ℕ) : A*(n+1)^d < 2 ^ ((A.size+d)*(n+2).size) := by
  let w := (n+2).size
  have hw : 1 ≤ w := Nat.size_pos.mpr (by omega)
  have hn : n+1 ≤ 2^w := (Nat.le_succ _).trans (Nat.lt_size_self (n+2)).le
  have h : A*(n+1)^d < 2^A.size * (2^w)^d :=
    (Nat.mul_lt_mul_of_pos_right (Nat.lt_size_self A) (Nat.pow_pos (by omega))).trans_le
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn d))
  rw [← pow_mul,← pow_add] at h
  apply h.trans_le
  apply Nat.pow_le_pow_right (by decide)
  rw [Nat.add_mul,Nat.mul_comm w d]
  exact Nat.add_le_add_right ((Nat.mul_one A.size).symm.trans_le (Nat.mul_le_mul_left _ hw)) _

theorem logarithmic_trace (e : Expr) (K d : ℕ) :
    ∃ C f L : ℕ, ∀ s : Store, Small s (need e) (K*(s.input.length+1)^d) →
      ∃ n ≤ C*(s.input.length+1)^f,
        let u := enter e (snapshot s (need e)) []
        run (Input.from s) n u = some (e.eval s) ∧
        ∀ j ≤ n, ∀ t, stateAt (Input.from s) j u = some t →
          (packed (L*(s.input.length+2).size) t).length ≤
            (room (depth e) (need e)*L)*(s.input.length+2).size ∧
          ∀ v ∈ live t, v < 2^(L*(s.input.length+2).size) := by
  have hm := bound_mul (bound_const K) (bound_pow d (bound_add bound_first (bound_const 1)))
  obtain ⟨C,f,hC⟩ := bound_comp (allowance_poly e) hm
  refine ⟨C,f,C.size+f,?_⟩
  intro s hs
  let n := s.input.length
  let m := K*(n+1)^d
  let w := (C.size+f)*(n+2).size
  have hh : allowance e m ≤ C*(n+1)^f := by
    simpa only [Nat.add_zero] using hC n 0
  have hw : allowance e m < 2^w := hh.trans_lt (pow_wordWidth C f n)
  obtain ⟨_,j,hj,H,_⟩ := closed_run e s m hs
  refine ⟨j,hj.trans hh,H.exec rfl _ le_rfl,?_⟩
  intro k hk t ht
  have hb := H.observe k hk t ht
  have hp := (packed_words w t _ _ hb hw).1
  refine ⟨?_,fun v hv => (hb.2 v hv).trans_lt hw⟩
  exact hp.trans_eq (Nat.mul_assoc ..).symm

end Grid.Register.RSpace
