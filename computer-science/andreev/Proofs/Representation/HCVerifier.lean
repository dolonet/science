import HCProjection

/-! A layered bounded-fan-in Boolean verifier for the directed Hamiltonian
cycle predicate. Each layer refers to wires of the preceding layer. -/

open scoped BigOperators
open Function
open DG285.HCProjection (Arc Hamiltonian FirstReturn fromIncidence)

namespace DG285.HCVerifier

/-- Leaves are wire references. Every internal node has at most two inputs. -/
inductive Formula (Wire : Type*)
  | ref (a : Wire)
  | const (a : Bool)
  | neg (a : Formula Wire)
  | and (a b : Formula Wire)
  | or (a b : Formula Wire)

namespace Formula

variable {W : Type*}

def eval (value : W → Bool) : Formula W → Bool
  | ref a => value a
  | const a => a
  | neg a => !(eval value a)
  | and a b => eval value a && eval value b
  | or a b => eval value a || eval value b

/-- Input references denote existing wires and contribute no gates. -/
def gates : Formula W → ℕ
  | ref _ => 0
  | const _ => 1
  | neg a => gates a + 1
  | and a b | or a b => gates a + gates b + 1

def any : (n : ℕ) → (Fin n → Formula W) → Formula W
  | 0, _ => const false
  | n + 1, term => or (term (Fin.last n)) (any n (term ∘ Fin.castSucc))

def all : (n : ℕ) → (Fin n → Formula W) → Formula W
  | 0, _ => const true
  | n + 1, term => and (term (Fin.last n)) (all n (term ∘ Fin.castSucc))

@[simp] theorem eval_any (value : W → Bool) (n : ℕ) (term : Fin n → Formula W) :
    eval value (any n term) = true ↔ ∃ i, eval value (term i) = true := by
  induction n with
  | zero => simp [any, eval]
  | succ n ih =>
    rw [any, eval, Bool.or_eq_true, ih]
    constructor
    · rintro (h | ⟨i, hi⟩)
      · exact ⟨Fin.last n, h⟩
      · exact ⟨i.castSucc, hi⟩
    · rintro ⟨i, hi⟩
      exact Fin.lastCases (fun h => Or.inl h) (fun j h => Or.inr ⟨j, h⟩) i hi

@[simp] theorem eval_all (value : W → Bool) (n : ℕ) (term : Fin n → Formula W) :
    eval value (all n term) = true ↔ ∀ i, eval value (term i) = true := by
  induction n with
  | zero => simp [all, eval]
  | succ n ih =>
    rw [all, eval, Bool.and_eq_true, ih]
    exact ⟨fun h i => Fin.lastCases h.1 h.2 i, fun h => ⟨h _, fun i => h i.castSucc⟩⟩

theorem gates_any_le (n cost : ℕ) (term : Fin n → Formula W)
    (bound : ∀ i, (term i).gates ≤ cost) :
    (any n term).gates ≤ 1 + n * (cost + 1) := by
  induction n with
  | zero => simp [any, gates]
  | succ n ih =>
    have h := ih (term ∘ Fin.castSucc) (fun i => bound i.castSucc)
    have hlast := bound (Fin.last n)
    simp only [any, gates, Nat.succ_mul]
    omega

theorem gates_all_le (n cost : ℕ) (term : Fin n → Formula W)
    (bound : ∀ i, (term i).gates ≤ cost) :
    (all n term).gates ≤ 1 + n * (cost + 1) := by
  induction n with
  | zero => simp [all, gates]
  | succ n ih =>
    have h := ih (term ∘ Fin.castSucc) (fun i => bound i.castSucc)
    have hlast := bound (Fin.last n)
    simp only [all, gates, Nat.succ_mul]
    omega

end Formula

variable {m : ℕ}

abbrev Input (m : ℕ) := Arc (Fin m) → Bool
abbrev Register (m : ℕ) := Option (Fin m)
abbrev Wire (m : ℕ) := Arc (Fin m) ⊕ Register m

/-- The state consists of the orbit frontier and a bit recording an early
return. The input arc wires stay available at every layer. -/
def initialRegister (root : Fin m) (r : Register m) : Formula (Wire m) :=
  .const (match r with | none => false | some v => decide (root = v))

def advance (root : Fin m) (t : ℕ) (r : Register m) : Formula (Wire m) :=
  match r with
  | some v => Formula.any m (fun u =>
      .and (.ref (.inr (some u))) (.ref (.inl (u, v))))
  | none => if t = 0 then .ref (.inr none)
      else .or (.ref (.inr none)) (.ref (.inr (some root)))

def degreeOne (edge : Fin m → Formula (Wire m)) : Formula (Wire m) :=
  .and (Formula.any m edge)
    (Formula.all m (fun u => Formula.all m (fun v =>
      if u = v then .const true else .neg (.and (edge u) (edge v)))))

def degreeTests (m : ℕ) : Formula (Wire m) :=
  .and
    (Formula.all m (fun u => degreeOne (fun v => .ref (.inl (u, v)))))
    (Formula.all m (fun v => degreeOne (fun u => .ref (.inl (u, v)))))

def output (root : Fin m) : Formula (Wire m) :=
  .and (degreeTests m) (.and (.ref (.inr (some root))) (.neg (.ref (.inr none))))

/-- Explicit architecture. Register wire `r` at a positive time receives
the formula for row `r` of the preceding transition. -/
structure Layered (m : ℕ) where
  steps : ℕ
  initial : Register m → Formula (Wire m)
  layer : Fin steps → Register m → Formula (Wire m)
  finish : Formula (Wire m)

def Layered.state (c : Layered m) (bits : Input m) (t : ℕ)
    (_ht : t ≤ c.steps) : Register m → Bool :=
  match t with
  | 0 => fun r => (c.initial r).eval (Sum.elim bits (fun _ => false))
  | t + 1 => fun r => (c.layer ⟨t, by omega⟩ r).eval
      (Sum.elim bits (c.state bits t (by omega)))

def Layered.eval (c : Layered m) (bits : Input m) : Bool :=
  c.finish.eval (Sum.elim bits (c.state bits c.steps (by omega)))

def Layered.gates (c : Layered m) : ℕ :=
  (∑ r, (c.initial r).gates) +
    (∑ t, ∑ r, (c.layer t r).gates) + c.finish.gates

def verifier (root : Fin m) : Layered m :=
  { steps := m
    initial := initialRegister root
    layer := fun t => advance root t.val
    finish := output root }

private theorem degreeOne_correct (values : Wire m → Bool)
    (edge : Fin m → Formula (Wire m)) :
    (degreeOne edge).eval values = true ↔ ∃! v, (edge v).eval values = true := by
  simp only [degreeOne, Formula.eval, Bool.and_eq_true, Formula.eval_any, Formula.eval_all]
  constructor
  · rintro ⟨⟨u, hu⟩, h⟩
    refine ⟨u, hu, fun v hv => ?_⟩
    by_contra hvu
    have hu' := h v u
    simp [hvu, Formula.eval, hv, hu] at hu'
  · rintro ⟨u, hu, unique⟩
    refine ⟨⟨u, hu⟩, ?_⟩
    intro v w
    by_cases h : v = w
    · simp [h, Formula.eval]
    · simp only [h, if_false, Formula.eval, Bool.not_eq_true', Bool.and_eq_false_iff]
      cases hv : (edge v).eval values
      · exact Or.inl rfl
      · right
        cases hw : (edge w).eval values
        · rfl
        · exact (h ((unique v hv).trans (unique w hw).symm)).elim

private theorem degrees_correct (bits : Input m) (state : Register m → Bool) :
    (degreeTests m).eval (Sum.elim bits state) = true ↔
      (∀ u, ∃! v, (u, v) ∈ fromIncidence bits) ∧
        (∀ v, ∃! u, (u, v) ∈ fromIncidence bits) := by
  unfold degreeTests
  rw [Formula.eval, Bool.and_eq_true, Formula.eval_all, Formula.eval_all]
  simp_rw [degreeOne_correct]
  simp [Formula.eval, fromIncidence]

private theorem frontier (root : Fin m) (bits : Input m) (σ : Equiv.Perm (Fin m))
    (arcs : ∀ u v, bits (u, v) = true ↔ σ u = v) :
    ∀ t (ht : t ≤ m) v,
      (verifier root).state bits t (show t ≤ m from ht) (some v) = true ↔ (σ : Fin m → Fin m)^[t] root = v := by
  intro t
  induction t with
  | zero =>
    intro ht v
    rw [Layered.state]
    simp [verifier, initialRegister, Formula.eval]
  | succ t ih =>
    intro ht v
    rw [Layered.state]
    change (Formula.any m (fun u =>
      Formula.and (Formula.ref (.inr (some u))) (Formula.ref (.inl (u, v))))).eval
      (Sum.elim bits ((verifier root).state bits t (show t ≤ m by omega))) = true ↔ _
    simp only [Formula.eval_any, Formula.eval, Sum.elim_inl, Sum.elim_inr, Bool.and_eq_true,
      arcs, iterate_succ_apply']
    simp_rw [ih (show t ≤ m by omega)]
    constructor
    · rintro ⟨u, rfl, h⟩
      exact h
    · intro h
      exact ⟨_, rfl, h⟩

private theorem earlyReturn (root : Fin m) (bits : Input m) (σ : Equiv.Perm (Fin m))
    (arcs : ∀ u v, bits (u, v) = true ↔ σ u = v) :
    ∀ t (ht : t ≤ m), (verifier root).state bits t (show t ≤ m from ht) none = true ↔
      ∃ j, 0 < j ∧ j < t ∧ (σ : Fin m → Fin m)^[j] root = root := by
  intro t
  induction t with
  | zero =>
    intro ht
    rw [Layered.state]
    simp [verifier, initialRegister, Formula.eval]
  | succ t ih =>
    intro ht
    rw [Layered.state]
    change (if t = 0 then Formula.ref (.inr none)
      else Formula.or (Formula.ref (.inr none)) (Formula.ref (.inr (some root)))).eval
      (Sum.elim bits ((verifier root).state bits t (show t ≤ m by omega))) = true ↔ _
    by_cases hz : t = 0
    · subst t
      simp only [if_pos rfl, Formula.eval, Sum.elim_inr, ih (Nat.zero_le m)]
      constructor <;> rintro ⟨j, hj, hj', _⟩ <;> omega
    · simp only [if_neg hz, Formula.eval, Sum.elim_inr, Bool.or_eq_true]
      rw [ih (show t ≤ m by omega), frontier root bits σ arcs t (show t ≤ m by omega) root]
      constructor
      · rintro (⟨j, hj, hj', hr⟩ | hr)
        · exact ⟨j, hj, by omega, hr⟩
        · exact ⟨t, by omega, by omega, hr⟩
      · rintro ⟨j, hj, hj', hr⟩
        by_cases heq : j = t
        · exact Or.inr (heq ▸ hr)
        · exact Or.inl ⟨j, hj, by omega, hr⟩

theorem verifier_correct (root : Fin m) (bits : Input m) :
    (verifier root).eval bits = true ↔ Hamiltonian root (fromIncidence bits) := by
  let state := (verifier root).state bits m (Nat.le_refl _)
  change (output root).eval (Sum.elim bits state) = true ↔ _
  rw [DG285.HCProjection.hamiltonian_iff_firstReturn]
  change ((degreeTests m).eval (Sum.elim bits state) && (state (some root) && !state none)) = true ↔ _
  rw [Bool.and_eq_true, Bool.and_eq_true, degrees_correct]
  have noEarly (σ : Equiv.Perm (Fin m)) (arcs : ∀ u v, (u, v) ∈ fromIncidence bits ↔ σ u = v) :
      (state (some root) = true ∧ (!state none) = true) ↔ FirstReturn σ root := by
    have harcs (u v : Fin m) : bits (u, v) = true ↔ σ u = v := by
      simpa [fromIncidence] using arcs u v
    have hfront := frontier root bits σ harcs m (Nat.le_refl _) root
    have hreturn := earlyReturn root bits σ harcs m (Nat.le_refl _)
    change state (some root) = true ↔ _ at hfront
    change state none = true ↔ _ at hreturn
    have hneg : (!state none) = true ↔ ¬state none = true := by
      cases state none <;> decide
    rw [hfront, hneg, hreturn]
    simp [FirstReturn, not_exists, not_and]
  constructor
  · rintro ⟨hdegree, hstates⟩
    obtain ⟨σ, arcs⟩ := (DG285.HCProjection.permutation_iff_degree_one _).mpr hdegree
    exact ⟨σ, (noEarly σ arcs).mp hstates, arcs⟩
  · rintro ⟨σ, first, arcs⟩
    exact ⟨(DG285.HCProjection.permutation_iff_degree_one _).mp ⟨σ, arcs⟩,
      (noEarly σ arcs).mpr first⟩

/-- The gate count is cubic in the number of vertices. Formula gates are
counted once per register and layer, including the final degree tests. -/
theorem verifier_gate_bound (root : Fin m) :
    (verifier root).gates ≤
      (m + 1) + m * ((m + 1) * (1 + 2 * m)) +
        (2 * (1 + m * (1 + m + (1 + m * (1 + (1 + 3 * m))) + 2)) + 4) := by
  let d := 1 + m + (1 + m * (1 + (1 + 3 * m))) + 1
  have oneBound (edge : Fin m → Formula (Wire m)) (he : ∀ i, (edge i).gates = 0) :
      (degreeOne edge).gates ≤ d := by
    have hex := Formula.gates_any_le m 0 edge (fun i => (he i).le)
    have hpair (u v : Fin m) :
        (if u = v then Formula.const true else Formula.neg (Formula.and (edge u) (edge v))).gates ≤ 2 := by
      split <;> simp [Formula.gates, he]
    have hall := Formula.gates_all_le m (1 + m * (2 + 1))
      (fun u => Formula.all m (fun v =>
        if u = v then Formula.const true else Formula.neg (Formula.and (edge u) (edge v))))
      (fun u => Formula.gates_all_le m 2 _ (hpair u))
    have hsum := Nat.add_le_add_right (Nat.add_le_add hex hall) 1
    change (degreeOne edge).gates ≤ d
    simpa [degreeOne, Formula.gates, d, Nat.mul_comm, Nat.add_comm,
      Nat.add_assoc, Nat.add_left_comm] using hsum
  have degBound : (degreeTests m).gates ≤ 2 * (1 + m * (d + 1)) + 1 := by
    have outBound := Formula.gates_all_le m d
      (fun u => degreeOne (fun v => .ref (.inl (u, v))))
      (fun _ => oneBound _ (fun _ => rfl))
    have inBound := Formula.gates_all_le m d
      (fun v => degreeOne (fun u => .ref (.inl (u, v))))
      (fun _ => oneBound _ (fun _ => rfl))
    simp only [degreeTests, Formula.gates, two_mul]
    exact Nat.add_le_add_right (Nat.add_le_add outBound inBound) _
  have initCount : (∑ r : Register m, (initialRegister root r).gates) = m + 1 := by
    simp [initialRegister, Formula.gates]
  have stepBound (t : Fin m) (r : Register m) :
      (advance root t.val r).gates ≤ 1 + 2 * m := by
    cases r with
    | none =>
      simp only [advance]
      split <;> simp [Formula.gates]
    | some v =>
      simpa [advance, Nat.mul_comm] using Formula.gates_any_le m 1
        (fun u => Formula.and (Formula.ref (.inr (some u) : Wire m))
          (Formula.ref (.inl (u, v))))
        (fun _ => Nat.le_refl _)
  have stepsBound : (∑ t : Fin m, ∑ r : Register m, (advance root t.val r).gates) ≤
      m * ((m + 1) * (1 + 2 * m)) := by
    calc
      _ ≤ ∑ t : Fin m, ∑ _r : Register m, (1 + 2 * m) :=
        Finset.sum_le_sum (fun t _ => Finset.sum_le_sum (fun r _ => stepBound t r))
      _ = _ := by simp [Nat.mul_comm]
  have endBound : (output root).gates ≤ 2 * (1 + m * (d + 1)) + 4 := by
    change (degreeTests m).gates + (0 + (0 + 1) + 1) + 1 ≤ _
    omega
  have total := Nat.add_le_add (Nat.add_le_add (Nat.le_of_eq initCount) stepsBound) endBound
  simpa [Layered.gates, verifier, d, Nat.add_assoc] using total

#print axioms verifier_correct
#print axioms verifier_gate_bound

end DG285.HCVerifier
