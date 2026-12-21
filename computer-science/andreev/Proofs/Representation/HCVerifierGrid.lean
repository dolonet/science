import Grid
import HCVerifier

/-! Compilation of layered verifier gates to the manuscript's Grid circuit. -/

open scoped BigOperators

namespace DG285.HCVerifier

open Grid (Circuit Node)

variable {n s : ℕ}

private def initialCircuit (n : ℕ) : Circuit n (n + 2) where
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
  outputColumn := Fin.last (n + 1)
  outputColumn_ne := by intro h; have := congrArg Fin.val h; simp at this

private theorem initial_input (x : Fin n → Bool) (a : Fin n) :
    Grid.eval (initialCircuit n) x ((initialCircuit n).input a) = x a := by
  rw [Grid.eval, Circuit.input_node]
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

private def append (c : Circuit n s) (g : NewGate s) : Circuit n (s + 1) where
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
  outputColumn := c.output.castSucc
  outputColumn_ne := by
    intro h
    have he := congrArg Fin.val h
    exact (Nat.ne_of_lt c.output.isLt) he

private theorem append_old (c : Circuit n s) (g : NewGate s)
    (x : Fin n → Bool) (i : Fin s) :
    Grid.eval (append c g) x i.castSucc = Grid.eval c x i := by
  rw [Grid.eval, Grid.eval]
  simp only [append, Fin.lastCases_castSucc]
  congr 1
  funext p
  exact append_old c g x (Grid.predecessor i p)
termination_by i.val
decreasing_by exact p.isLt

private theorem append_last (c : Circuit n s) (g : NewGate s) (x : Fin n → Bool) :
    Grid.eval (append c g) x (Fin.last s) =
      Grid.compute g.toNode x (Grid.eval c x) := by
  rw [Grid.eval]
  simp only [append, Fin.lastCases_last]
  congr 1
  funext p
  exact append_old c g x p

private structure Extension (c : Circuit n s) where
  size : ℕ
  le : s ≤ size
  circuit : Circuit n size
  preserve : ∀ x i, Grid.eval circuit x (Fin.castLE le i) = Grid.eval c x i

private def Extension.refl (c : Circuit n s) : Extension c :=
  ⟨s, Nat.le_refl _, c, fun _ _ => rfl⟩

private def Extension.trans {c : Circuit n s} (a : Extension c) (b : Extension a.circuit) :
    Extension c :=
  ⟨b.size, a.le.trans b.le, b.circuit, fun x i => by
    exact (b.preserve x (Fin.castLE a.le i)).trans (a.preserve x i)⟩

private def Extension.one (c : Circuit n s) (g : NewGate s) : Extension c :=
  ⟨s + 1, Nat.le_succ _, append c g, append_old c g⟩

private def Extension.liftWire {c : Circuit n s} (e : Extension c) (i : Fin s) : Fin e.size :=
  Fin.castLE e.le i

private theorem Extension.eval_liftWire {c : Circuit n s} (e : Extension c)
    (x : Fin n → Bool) (i : Fin s) :
    Grid.eval e.circuit x (e.liftWire i) = Grid.eval c x i :=
  e.preserve x i

private theorem compile_formula {W : Type*} (f : Formula W) (c : Circuit n s)
    (wire : W → Fin s) :
    ∃ (e : Extension c) (out : Fin e.size),
      e.size = s + f.gates ∧ ∀ x,
        Grid.eval e.circuit x out = f.eval (fun w => Grid.eval c x (wire w)) := by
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
      change Grid.eval (append e.circuit (.unary i Bool.not)) x (Fin.last e.size) = _
      rw [append_last]
      change (!Grid.eval e.circuit x i) = _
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
      change Grid.eval (append e'.circuit (.binary (e'.liftWire i) j Bool.and)) x (Fin.last e'.size) = _
      rw [append_last]
      change (Grid.eval e'.circuit x (e'.liftWire i) && Grid.eval e'.circuit x j) = _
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
      change Grid.eval (append e'.circuit (.binary (e'.liftWire i) j Bool.or)) x (Fin.last e'.size) = _
      rw [append_last]
      change (Grid.eval e'.circuit x (e'.liftWire i) || Grid.eval e'.circuit x j) = _
      rw [e'.eval_liftWire, hi, hj]
      simp only [e.eval_liftWire, Formula.eval]

private theorem compile_block {W : Type*} (count : ℕ) (f : Fin count → Formula W)
    (c : Circuit n s) (wire : W → Fin s) :
    ∃ (e : Extension c) (out : Fin count → Fin e.size),
      e.size = s + ∑ i, (f i).gates ∧ ∀ x i,
        Grid.eval e.circuit x (out i) = (f i).eval (fun w => Grid.eval c x (wire w)) := by
  induction count generalizing s with
  | zero =>
    exact ⟨Extension.refl c, Fin.elim0, by simp [Extension.refl], fun _ i => i.elim0⟩
  | succ count ih =>
    obtain ⟨e, previous, hs, hprevious⟩ := ih (f ∘ Fin.castSucc) c wire
    obtain ⟨e', last, hsize, hlast⟩ :=
      compile_formula (f (Fin.last count)) e.circuit (fun w => e.liftWire (wire w))
    refine ⟨e.trans e', Fin.lastCases last (e'.liftWire ∘ previous), ?_, ?_⟩
    · change e'.size = _
      rw [hsize, hs, Fin.sum_univ_castSucc, Nat.add_assoc]
      rfl
    · intro x i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [Fin.lastCases_last]
        exact (hlast x).trans (congrArg (fun values => (f (Fin.last count)).eval values)
          (funext fun w => e.eval_liftWire x (wire w)))
      · simp only [Fin.lastCases_castSucc, Function.comp_apply]
        exact (e'.eval_liftWire x (previous j)).trans (hprevious x j)

private theorem compile_registers {W : Type*} {m : ℕ} (f : Register m → Formula W)
    (c : Circuit n s) (wire : W → Fin s) :
    ∃ (e : Extension c) (out : Register m → Fin e.size),
      e.size = s + ∑ r, (f r).gates ∧ ∀ x r,
        Grid.eval e.circuit x (out r) = (f r).eval (fun w => Grid.eval c x (wire w)) := by
  let enum := finSuccEquiv m
  obtain ⟨e, out, hs, hout⟩ := compile_block (m + 1) (f ∘ enum) c wire
  refine ⟨e, out ∘ enum.symm, ?_, ?_⟩
  · rw [hs]
    exact congrArg (s + ·)
      (Fintype.sum_equiv enum (fun i => (f (enum i)).gates) (fun r => (f r).gates) (fun _ => rfl))
  · intro x r
    simpa [enum] using hout x (enum.symm r)

variable {m : ℕ}

private def arcInput (x : Fin (m * m) → Bool) : Input m :=
  fun a => x (finProdFinEquiv a)

private def arcWire (a : DG285.HCProjection.Arc (Fin m)) : Fin (m * m + 2) :=
  (initialCircuit (m * m)).input (finProdFinEquiv a)

private def spareWire : Fin (m * m + 2) := (initialCircuit (m * m)).output

private theorem spareWire_false (x : Fin (m * m) → Bool) :
    Grid.eval (initialCircuit (m * m)) x (spareWire (m := m)) = false := by
  rw [Grid.eval]
  simp [spareWire, initialCircuit, Grid.compute]

private theorem compile_state (c : Layered m) (t : ℕ) (ht : t ≤ c.steps) :
    ∃ (e : Extension (initialCircuit (m * m))) (out : Register m → Fin e.size),
      e.size = m * m + 2 + (∑ r, (c.initial r).gates) +
        (∑ p : Fin t, ∑ r, (c.layer (Fin.castLE ht p) r).gates) ∧
      ∀ x r, Grid.eval e.circuit x (out r) = c.state (arcInput x) t ht r := by
  induction t with
  | zero =>
    let wire : Wire m → Fin (m * m + 2) := Sum.elim arcWire (fun _ => spareWire)
    obtain ⟨e, out, hs, hout⟩ := compile_registers c.initial (initialCircuit (m * m)) wire
    refine ⟨e, out, by simpa using hs, ?_⟩
    intro x r
    rw [Layered.state, hout]
    congr 1
    funext w
    rcases w with a | _
    · exact initial_input x _
    · exact spareWire_false x
  | succ t ih =>
    have ht' : t ≤ c.steps := by omega
    obtain ⟨e, out, hs, hout⟩ := ih ht'
    let now : Fin c.steps := ⟨t, by omega⟩
    let wire : Wire m → Fin e.size := Sum.elim (e.liftWire ∘ arcWire) out
    obtain ⟨e', out', hs', hout'⟩ := compile_registers (c.layer now) e.circuit wire
    refine ⟨e.trans e', out', ?_, ?_⟩
    · change e'.size = _
      rw [hs', hs, Fin.sum_univ_castSucc, Nat.add_assoc]
      rfl
    · intro x r
      rw [Layered.state]
      change Grid.eval e'.circuit x (out' r) = (c.layer now r).eval _
      rw [hout']
      congr 1
      funext w
      rcases w with a | reg
      · exact (e.eval_liftWire x (arcWire a)).trans (initial_input x _)
      · exact hout x reg

/-- An actual Grid circuit with exactly one input node per arc and at most
one fresh node per formula gate, plus three extra nodes. -/
theorem compile_layered (c : Layered m) :
    ∃ (s : ℕ) (grid : Circuit (m * m) s),
      s = m * m + 3 + c.gates ∧
      ∀ x, Grid.accepted grid x ↔ c.eval (arcInput x) = true := by
  obtain ⟨e, out, hs, hout⟩ := compile_state c c.steps (Nat.le_refl _)
  let wire : Wire m → Fin e.size := Sum.elim (e.liftWire ∘ arcWire) out
  obtain ⟨e', result, hs', hresult⟩ := compile_formula c.finish e.circuit wire
  let grid := append e'.circuit (.unary result id)
  refine ⟨e'.size + 1, grid, ?_, ?_⟩
  · rw [hs', hs]
    simp only [Layered.gates]
    have castId (i : Fin c.steps) : Fin.castLE (Nat.le_refl _) i = i := rfl
    simp only [castId]
    omega
  · intro x
    change Grid.eval grid x (Fin.last _) = true ↔ _
    rw [show Grid.eval grid x (Fin.last _) = Grid.eval e'.circuit x result from
      append_last e'.circuit (.unary result id) x, hresult]
    unfold Layered.eval
    have identical : (fun w => Grid.eval e.circuit x (wire w)) =
        Sum.elim (arcInput x) (c.state (arcInput x) c.steps (Nat.le_refl _)) := by
      funext w
      rcases w with a | reg
      · exact (e.eval_liftWire x (arcWire a)).trans (initial_input x _)
      · exact hout x reg
    rw [identical]

/-- The directed HC verifier has `m²` arc inputs and cubic size in the
Grid model used by the row-table reduction. -/
theorem hamiltonian_grid_verifier (root : Fin m) :
    ∃ (s : ℕ) (grid : Circuit (m * m) s),
      s ≤ m * m + 3 + ((m + 1) + m * ((m + 1) * (1 + 2 * m)) +
        (2 * (1 + m * (1 + m + (1 + m * (1 + (1 + 3 * m))) + 2)) + 4)) ∧
      ∀ bits : Input m, Grid.accepted grid (bits ∘ finProdFinEquiv.symm) ↔
        DG285.HCProjection.Hamiltonian root (DG285.HCProjection.fromIncidence bits) := by
  obtain ⟨s, grid, hs, heval⟩ := compile_layered (verifier root)
  refine ⟨s, grid, hs ▸ Nat.add_le_add_left (verifier_gate_bound root) _, ?_⟩
  intro bits
  rw [heval]
  have hbits : arcInput (bits ∘ finProdFinEquiv.symm) = bits := by
    funext a
    simp [arcInput]
  rw [hbits, verifier_correct]

/-- The arithmetic form used to compose the verifier with polynomial field
size bounds. The input ordering is the standard row-major arc equivalence. -/
theorem hamiltonian_grid_verifier_cubic (root : Fin m) :
    ∃ (s : ℕ) (grid : Circuit (m * m) s),
      s ≤ 10 * (m + 1)^3 ∧
      ∀ bits : Input m, Grid.accepted grid (bits ∘ finProdFinEquiv.symm) ↔
        DG285.HCProjection.Hamiltonian root (DG285.HCProjection.fromIncidence bits) := by
  obtain ⟨s, grid, hs, heval⟩ := hamiltonian_grid_verifier root
  refine ⟨s, grid, hs.trans ?_, heval⟩
  have hleft : m * m + 3 + ((m + 1) + m * ((m + 1) * (1 + 2 * m)) +
      (2 * (1 + m * (1 + m + (1 + m * (1 + (1 + 3 * m))) + 2)) + 4)) =
      8 * m^3 + 10 * m^2 + 10 * m + 10 := by ring
  have hright : 10 * (m + 1)^3 = 10 * m^3 + 30 * m^2 + 30 * m + 10 := by ring
  rw [hleft, hright]
  omega

#print axioms compile_layered
#print axioms hamiltonian_grid_verifier
#print axioms hamiltonian_grid_verifier_cubic

end DG285.HCVerifier
