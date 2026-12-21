import FitGate

namespace Andreev.Modular

variable {p : ℕ} {L G A : Type}

abbrev Wire (L G : Type) := Bool ⊕ L ⊕ G

def signal (b : Bool → A) (v : L → A) (a : G → A) : Wire L G → A
  | .inl r => b r
  | .inr (.inl i) => v i
  | .inr (.inr g) => a g

def height (r : G → ℕ) : Wire L G → ℕ := signal (fun _ => 0) (fun _ => 0) (fun g => r g + 1)

/-- Constants and inputs have height zero. Gate fan-in is arbitrary and wires
may be repeated, including at the same gate. -/
structure Net (p : ℕ) (L G : Type) where
  arity : G → ℕ
  pred : (g : G) → Fin (arity g) → Wire L G
  kind : G → Op p
  rank : G → ℕ
  lower : ∀ g i, height rank (pred g i) ≤ rank g
  output : Wire L G

namespace Net

variable (c : Net p L G)

def depth := height c.rank c.output

noncomputable def values (v : L → Bool) : ℕ → G → Bool
  | 0 => fun _ => false
  | k+1 => fun g => (c.kind g).eval (fun i => signal id v (values v k) (c.pred g i))

theorem stable (v : L → Bool) (k l : ℕ) (w : Wire L G)
    (hk : height c.rank w ≤ k) (hl : height c.rank w ≤ l) :
    signal id v (c.values v k) w = signal id v (c.values v l) w := by
  induction k generalizing l w with
  | zero =>
    rcases w with r|i|g
    · rfl
    · rfl
    · change c.rank g + 1 ≤ 0 at hk
      omega
  | succ k ih =>
    rcases w with r|i|g
    · rfl
    · rfl
    · change c.rank g + 1 ≤ k + 1 at hk
      change c.rank g + 1 ≤ l at hl
      cases l with
      | zero => omega
      | succ l =>
        simp only [signal,values]
        apply congrArg (c.kind g).eval
        funext i
        exact ih l (c.pred g i) ((c.lower g i).trans (by omega)) ((c.lower g i).trans (by omega))

noncomputable def actual (v : L → Bool) (w : Wire L G) :=
  signal id v (c.values v (height c.rank w)) w

theorem actual_gate (v : L → Bool) (g : G) :
    c.actual v (.inr (.inr g)) =
      (c.kind g).eval (fun i => c.actual v (c.pred g i)) := by
  change c.values v (c.rank g + 1) g = _
  rw [values]
  apply congrArg (c.kind g).eval
  funext i
  exact c.stable v _ _ _ (c.lower g i) le_rfl

def Computes (f : (L → Bool) → Prop) : Prop :=
  ∀ v, c.actual v c.output = true ↔ f v

#print axioms Andreev.Modular.Net.stable
#print axioms Andreev.Modular.Net.actual_gate

end Net
end Andreev.Modular
