import HCVerifier
import RawCircuit

/-! Compile Boolean formulas to topologically ordered raw circuits. -/

namespace Andreev.VNP

open DG285.HCVerifier Andreev.Network
open DG285.Grid (Node)

variable {n s : ℕ}

private def initialCircuit (n : ℕ) : RawCircuit n (n + 1) where
  node j := if h : j.val < n then .input ⟨j.val, h⟩ else .constant false
  input a := Fin.castLE (by omega) a
  input_node a := by simp [a.isLt]
  node_input j a := by
    intro heq
    dsimp only at heq
    split at heq
    · have h := Node.input.inj heq
      exact Fin.ext (show j.val = a.val from congrArg Fin.val h)
    · cases heq
  output := ⟨n, by omega⟩

private theorem initial_input (x : Fin n → Bool) (a : Fin n) :
    RawCircuit.eval (initialCircuit n) x ((initialCircuit n).input a) = x a := by
  rw [RawCircuit.eval, RawCircuit.input_node]
  rfl

private inductive NewGate (s : ℕ)
  | constant (b : Bool)
  | unary (i : Fin s) (f : Bool → Bool)
  | binary (i j : Fin s) (f : Bool → Bool → Bool)

private def NewGate.toNode (g : NewGate s) : Node n s :=
  match g with
  | .constant b => .constant b
  | .unary i f => .unary i f
  | .binary i j f => .binary i j f

private def append (c : RawCircuit n s) (g : NewGate s) : RawCircuit n (s + 1) where
  node := Fin.lastCases g.toNode c.node
  input a := (c.input a).castSucc
  input_node a := by simp [c.input_node]
  node_input j a := by
    refine Fin.lastCases ?_ ?_ j
    · simp only [Fin.lastCases_last]
      cases g <;> intro h <;> cases h
    · intro i
      simp only [Fin.lastCases_castSucc]
      intro h
      rw [c.node_input i a h]
  output := Fin.last s

private theorem append_old (c : RawCircuit n s) (g : NewGate s)
    (x : Fin n → Bool) (i : Fin s) :
    RawCircuit.eval (append c g) x i.castSucc = RawCircuit.eval c x i := by
  rw [RawCircuit.eval, RawCircuit.eval]
  simp only [append, Fin.lastCases_castSucc]
  congr 1
  funext p
  exact append_old c g x (DG285.Grid.predecessor i p)
termination_by i.val
decreasing_by exact p.isLt

private theorem append_last (c : RawCircuit n s) (g : NewGate s) (x : Fin n → Bool) :
    RawCircuit.eval (append c g) x (Fin.last s) =
      DG285.Grid.compute g.toNode x (RawCircuit.eval c x) := by
  rw [RawCircuit.eval]
  simp only [append, Fin.lastCases_last]
  congr 1
  funext p
  exact append_old c g x p

private structure Extension (c : RawCircuit n s) where
  size : ℕ
  le : s ≤ size
  circuit : RawCircuit n size
  preserve : ∀ x i, RawCircuit.eval circuit x (Fin.castLE le i) = RawCircuit.eval c x i

private def Extension.refl (c : RawCircuit n s) : Extension c :=
  ⟨s, Nat.le_refl _, c, fun _ _ => rfl⟩

private def Extension.trans {c : RawCircuit n s} (a : Extension c) (b : Extension a.circuit) :
    Extension c :=
  ⟨b.size, a.le.trans b.le, b.circuit, fun x i => by
    exact (b.preserve x (Fin.castLE a.le i)).trans (a.preserve x i)⟩

private def Extension.one (c : RawCircuit n s) (g : NewGate s) : Extension c :=
  ⟨s + 1, Nat.le_succ _, append c g, append_old c g⟩

private def Extension.liftWire {c : RawCircuit n s} (e : Extension c) (i : Fin s) : Fin e.size :=
  Fin.castLE e.le i

private theorem Extension.eval_liftWire {c : RawCircuit n s} (e : Extension c)
    (x : Fin n → Bool) (i : Fin s) :
    RawCircuit.eval e.circuit x (e.liftWire i) = RawCircuit.eval c x i :=
  e.preserve x i

private theorem compile_formula {W : Type} (f : Formula W) (c : RawCircuit n s)
    (wire : W → Fin s) :
    ∃ (e : Extension c) (out : Fin e.size),
      e.size = s + f.gates ∧ ∀ x,
        RawCircuit.eval e.circuit x out = f.eval (fun w => RawCircuit.eval c x (wire w)) := by
  induction f generalizing s with
  | ref w =>
    exact ⟨Extension.refl c, wire w, by simp [Extension.refl, Formula.gates], fun _ => rfl⟩
  | const b =>
    refine ⟨Extension.one c (.constant b), Fin.last s, rfl, ?_⟩
    intro x
    exact append_last c (.constant b) x
  | neg a ih =>
    obtain ⟨e, i, hs, hi⟩ := ih c wire
    let final := Extension.one e.circuit (.unary i Bool.not)
    refine ⟨e.trans final, Fin.last e.size, ?_, ?_⟩
    · change e.size + 1 = _
      rw [hs]
      simp only [Formula.gates, Nat.add_assoc]
    · intro x
      change RawCircuit.eval (append e.circuit (.unary i Bool.not)) x (Fin.last e.size) = _
      rw [append_last]
      change (!RawCircuit.eval e.circuit x i) = (Formula.neg a).eval _
      rw [hi]
      rfl
  | and a b iha ihb =>
    obtain ⟨e, i, hs, hi⟩ := iha c wire
    obtain ⟨e', j, hs', hj⟩ := ihb e.circuit (fun w => e.liftWire (wire w))
    let final := Extension.one e'.circuit (.binary (e'.liftWire i) j Bool.and)
    refine ⟨e.trans (e'.trans final), Fin.last e'.size, ?_, ?_⟩
    · change e'.size + 1 = _
      rw [hs', hs]
      simp only [Formula.gates, Nat.add_assoc]
    · intro x
      change RawCircuit.eval (append e'.circuit (.binary (e'.liftWire i) j Bool.and))
        x (Fin.last e'.size) = _
      rw [append_last]
      change (RawCircuit.eval e'.circuit x (e'.liftWire i) && RawCircuit.eval e'.circuit x j) = _
      rw [e'.eval_liftWire, hi, hj]
      simp only [e.eval_liftWire, Formula.eval]
  | or a b iha ihb =>
    obtain ⟨e, i, hs, hi⟩ := iha c wire
    obtain ⟨e', j, hs', hj⟩ := ihb e.circuit (fun w => e.liftWire (wire w))
    let final := Extension.one e'.circuit (.binary (e'.liftWire i) j Bool.or)
    refine ⟨e.trans (e'.trans final), Fin.last e'.size, ?_, ?_⟩
    · change e'.size + 1 = _
      rw [hs', hs]
      simp only [Formula.gates, Nat.add_assoc]
    · intro x
      change RawCircuit.eval (append e'.circuit (.binary (e'.liftWire i) j Bool.or))
        x (Fin.last e'.size) = _
      rw [append_last]
      change (RawCircuit.eval e'.circuit x (e'.liftWire i) || RawCircuit.eval e'.circuit x j) = _
      rw [e'.eval_liftWire, hi, hj]
      simp only [e.eval_liftWire, Formula.eval]

/-- Each formula gate adds one node. The extra nodes provide an initial
output and copy the formula result to the circuit's final node. -/
theorem compile_boolean {W : Type} {n : ℕ} (e : W ≃ Fin n) (f : Formula W) :
    ∃ (m : ℕ) (c : RawCircuit n m), m ≤ n + f.gates + 3 ∧ ∀ x,
      c.accepted x ↔ f.eval (x ∘ e) = true := by
  let c := initialCircuit n
  obtain ⟨ext, out, hsize, hout⟩ := compile_formula f c (c.input ∘ e)
  let result := append ext.circuit (.unary out id)
  refine ⟨ext.size + 1, result, by omega, ?_⟩
  intro x
  change RawCircuit.eval result x (Fin.last ext.size) = true ↔ f.eval (x ∘ e) = true
  rw [append_last]
  change RawCircuit.eval ext.circuit x out = true ↔ _
  rw [hout]
  simp only [Function.comp_apply, c, initial_input]
  rfl

#print axioms Andreev.VNP.compile_boolean

end Andreev.VNP
