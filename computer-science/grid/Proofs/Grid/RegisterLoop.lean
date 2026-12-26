import Grid.RegisterBasic

/-! A bounded accumulator. Its expression need only agree on reachable
iterations. Neither the invariant nor the intended values are code. -/
namespace Grid.Register
variable {ι κ : Type}

variable {C : Context ι} {n b f : ι → ℕ} {p : ι → Bool}

def frame (C : Context ι) (n : ι → ℕ) (v : ι → ℕ → ℕ) : Context (Σ i, Fin (n i)) :=
  fun z => ((C z.1).push z.2.val).push (v z.1 z.2.val)

theorem Have.loop (hn : Have C n) (hb : Have C b) (v : ι → ℕ → ℕ)
    (h0 : Have C (fun i => v i 0))
    (hstep : Have (frame C n v) (fun z => v z.1 (z.2.val+1)))
    (hbound : ∀ i j, j < n i → v i (j+1) ≤ b i) :
    Have C (fun i => v i (n i)) := by
  obtain ⟨pn,en⟩ := hn
  obtain ⟨pb,eb⟩ := hb
  obtain ⟨pa,ea⟩ := h0
  obtain ⟨pq,eq⟩ := hstep
  refine ⟨.loop pn pb pa pq,fun i => ?_⟩
  simp only [Expr.eval,en,eb,ea]
  suffices hh : ∀ k, k ≤ n i → iterate
      (fun j z => Min.min (b i) (pq.eval (((C i).push j).push z))) (v i 0) k = v i k from
    hh _ le_rfl
  intro k hk
  induction k with
  | zero => rfl
  | succ k ih =>
    have he : pq.eval (((C i).push k).push (v i k)) = v i (k+1) := eq ⟨i,⟨k,hk⟩⟩
    rw [iterate,ih (by omega),he,min_eq_right (hbound i k hk)]

theorem Have.inFrame (h : Have C f) (n : ι → ℕ) (v : ι → ℕ → ℕ) :
    Have (frame C n v) (fun i => f i.1) :=
  ((h.restrict (fun i : Σ j, Fin (n j) => i.1)).push (fun i => i.2.val)).push
    (fun i => v i.1 i.2.val)

theorem Test.inFrame (h : Test C p) (n : ι → ℕ) (v : ι → ℕ → ℕ) :
    Test (frame C n v) (fun i => p i.1) := h.nat.inFrame n v

theorem counter (C : Context ι) (n : ι → ℕ) (v : ι → ℕ → ℕ) :
    Have (frame C n v) (fun i => i.2.val) := Have.slot 1

theorem current (C : Context ι) (n : ι → ℕ) (v : ι → ℕ → ℕ) :
    Have (frame C n v) (fun i => v i.1 i.2.val) := Have.slot 0

end Grid.Register
