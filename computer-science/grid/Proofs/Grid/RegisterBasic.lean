import Grid.RegisterRename

/-! Composition rules for scalar expressions and predicates.
A context describes all stores for which the expression is required. -/
namespace Grid.Register
variable {ι κ : Type}

variable {C : Context ι} {f g : ι → ℕ} {p q r : ι → Bool}

namespace Have

theorem const (v : ℕ) : Have C (fun _ => v) := ⟨.lit v,fun _ => rfl⟩
theorem length : Have C (fun i => (C i).input.length) := ⟨.length,fun _ => rfl⟩
theorem slot (j : ℕ) : Have C (fun i => (C i).slot j) := ⟨.slot j,fun _ => rfl⟩

theorem congr (h : Have C f) (he : ∀ i, f i = g i) : Have C g := (funext he : f = g) ▸ h

theorem restrict (h : Have C f) (σ : κ → ι) :
    Have (C ∘ σ) (fun j => f (σ j)) := by
  obtain ⟨a,ha⟩ := h
  exact ⟨a,fun j => ha (σ j)⟩

theorem push (h : Have C f) (v : ι → ℕ) :
    Have (fun i => (C i).push (v i)) f := by
  obtain ⟨a,ha⟩ := h
  refine ⟨a.rename Nat.succ,fun i => ?_⟩
  exact (a.rename_eq (s:=C i) (t:=(C i).push (v i)) (r:=Nat.succ) ⟨rfl,rfl,fun _ => rfl⟩).trans (ha i)

theorem input (h : Have C f) : Test C (fun i => bit (C i).input (f i)) := by
  obtain ⟨a,ha⟩ := h
  exact ⟨.input a,fun i => by simp only [Expr.eval,ha]⟩

theorem peek (h : Have C f) : Test C (fun i => bit (C i).vector (f i)) := by
  obtain ⟨a,ha⟩ := h
  exact ⟨.peek a,fun i => by simp only [Expr.eval,ha]⟩

theorem digits (h : Have C f) : Have C (fun i => CircuitRun.binarySize (f i)) := by
  obtain ⟨a,ha⟩ := h
  exact ⟨.digits a,fun i => by simp only [Expr.eval,ha]⟩

theorem op (h : Have C f) (k : Have C g) (o : Op) :
    Have C (fun i => o.run (f i) (g i)) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := k
  exact ⟨.op o a b,fun i => by simp only [Expr.eval,ha,hb]⟩

theorem add (h : Have C f) (k : Have C g) :
    Have C (fun i => f i + g i) := h.op k .plus
theorem sub (h : Have C f) (k : Have C g) :
    Have C (fun i => f i - g i) := h.op k .minus
theorem mul (h : Have C f) (k : Have C g) :
    Have C (fun i => f i * g i) := h.op k .times
theorem div (h : Have C f) (k : Have C g) :
    Have C (fun i => f i / g i) := h.op k .quot
theorem mod (h : Have C f) (k : Have C g) :
    Have C (fun i => f i % g i) := h.op k .rem
theorem max (h : Have C f) (k : Have C g) :
    Have C (fun i => max (f i) (g i)) := h.op k .largest
theorem min (h : Have C f) (k : Have C g) :
    Have C (fun i => min (f i) (g i)) := h.op k .smallest
theorem eq (h : Have C f) (k : Have C g) :
    Test C (fun i => decide (f i = g i)) := h.op k .eq
theorem le (h : Have C f) (k : Have C g) :
    Test C (fun i => decide (f i ≤ g i)) := h.op k .le
theorem lt (h : Have C f) (k : Have C g) :
    Test C (fun i => decide (f i < g i)) := h.op k .lt

end Have

namespace Test
theorem const (b : Bool) : Test C (fun _ => b) := Have.const b.toNat
theorem nat (h : Test C p) : Have C (fun i => (p i).toNat) := h
theorem congr (h : Test C p) (he : ∀ i, p i = q i) : Test C q := (funext he : p = q) ▸ h
theorem restrict (h : Test C p) (σ : κ → ι) : Test (C ∘ σ) (fun j => p (σ j)) :=
  h.nat.restrict σ
theorem push (h : Test C p) (v : ι → ℕ) : Test (fun i => (C i).push (v i)) p :=
  h.nat.push v

theorem branch (h : Test C p) (hf : Have C f) (hg : Have C g) :
    Have C (fun i => if p i then f i else g i) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := hf
  obtain ⟨c,hc⟩ := hg
  refine ⟨.branch a b c,fun i => ?_⟩
  simp only [Expr.eval,ha,hb,hc]; cases p i <;> rfl

theorem choose (h : Test C p) (hq : Test C q) (hr : Test C r) :
    Test C (fun i => if p i then q i else r i) :=
  (h.branch hq.nat hr.nat).congr (by intro i; dsimp only; cases p i <;> rfl)

theorem and (h : Test C p) (hq : Test C q) : Test C (fun i => p i && q i) :=
  (h.choose hq (const false)).congr (by intro i; cases p i <;> rfl)

theorem or (h : Test C p) (hq : Test C q) : Test C (fun i => p i || q i) :=
  (h.choose (const true) hq).congr (by intro i; cases p i <;> rfl)

theorem not (h : Test C p) : Test C (fun i => !(p i)) :=
  (h.choose (const false) (const true)).congr (by intro i; cases p i <;> rfl)

end Test
end Grid.Register
