import GateNet

namespace Andreev.Modular

variable {p t : ℕ} [Fact p.Prime] {I L G : Type} [DecidableEq I] [Fintype I]

namespace Net

variable (c : Net p L G) (b : L → Finset I → Bool)
  (F : (g : G) → (Fin (c.arity g) → ZMod p) → ZMod p)

noncomputable def poly : ℕ → Wire L G → Finset I → ZMod p
  | 0 => fun w x => signal (flag p) (fun j => flag p (b j x)) (fun _ => 0) w
  | k+1 => fun w x => signal (flag p) (fun j => flag p (b j x))
      (fun g => F g (fun i => poly k (c.pred g i) x)) w

theorem poly_degree (ht : 0 < t)
    (hb : ∀ j, Deg I (ZMod p) 1 (fun x => flag p (b j x)))
    (hf : ∀ g d (v : Fin (c.arity g) → Finset I → ZMod p), (∀ i, Deg I (ZMod p) d (v i)) →
      Deg I (ZMod p) (factor p t * d) (fun x => F g (fun i => v i x)))
    (k : ℕ) (w : Wire L G) :
    Deg I (ZMod p) (factor p t ^ k) (c.poly b F k w) := by
  have hp : 1 ≤ factor p t := Nat.mul_pos ht (Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt)
  induction k generalizing w with
  | zero =>
    rw [pow_zero]
    rcases w with r|j|_
    · exact Deg.fixed (flag p r)
    · exact hb j
    · exact Deg.fixed 0
  | succ k ih =>
    rcases w with r|j|g
    · exact Deg.fixed (flag p r)
    · exact (hb j).le (Nat.one_le_pow _ _ hp)
    · rw [pow_succ']
      exact hf g _ (fun i => c.poly b F k (c.pred g i)) (fun i => ih _)

theorem poly_agrees (x : Finset I)
    (hf : ∀ g, F g (fun i => flag p (c.actual (fun j => b j x) (c.pred g i))) =
      flag p (c.actual (fun j => b j x) (.inr (.inr g))))
    (k : ℕ) (w : Wire L G) (hk : height c.rank w ≤ k) :
    c.poly b F k w x = flag p (c.actual (fun j => b j x) w) := by
  induction k generalizing w with
  | zero =>
    rcases w with r|j|g
    · rfl
    · rfl
    · change c.rank g + 1 ≤ 0 at hk
      omega
  | succ k ih =>
    rcases w with r|j|g
    · rfl
    · rfl
    · change c.rank g + 1 ≤ k + 1 at hk
      change F g (fun i => c.poly b F k (c.pred g i) x) = _
      rw [← hf g]
      apply congrArg (F g)
      funext i
      exact ih _ ((c.lower g i).trans (by omega))

#print axioms Andreev.Modular.Net.poly_degree
#print axioms Andreev.Modular.Net.poly_agrees

end Net
end Andreev.Modular
