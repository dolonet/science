import BuildInput
import FieldSelection

namespace Andreev.Bit

open Andreev.Network Andreev.Routing Andreev.Unroll DG285.Membership.FieldInput

private def prepField (B s : ℕ) (hs : 2 ≤ s)
    (u : FieldScope) (hu : ∀ p, u = .powers p → p.Prime) : FieldChoice := by
  cases u with
  | all => exact primeAbove (target B s)
  | primes => exact primeAbove (target B s)
  | powers p =>
    letI : Fact p.Prime := ⟨hu p rfl⟩
    exact powerAbove p (target B s) (target_bounds B hs).2.1

private theorem target_le_prepField (B s : ℕ) (hs : 2 ≤ s)
    (u : FieldScope) (hu : ∀ p, u = .powers p → p.Prime) :
    target B s ≤ (prepField B s hs u hu).q := by
  have ha := (target_bounds B hs).2.1
  cases u with
  | all => exact (primeAbove_bounds ha).2.1.le
  | primes => exact (primeAbove_bounds ha).2.1.le
  | powers p =>
    letI : Fact p.Prime := ⟨hu p rfl⟩
    exact (powerAbove_bounds p ha).1.le

private theorem choice_degree (a : FieldChoice) : a.f.natDegree = a.d :=
  DG29.Presentation.degree a.p a.d

private theorem choice_order (a : FieldChoice) : Q a.f = a.q :=
  congrArg (fun d => a.p ^ d) (choice_degree a)

private theorem prepRoom (a : FieldChoice) {s : ℕ} (hs : 2 ≤ s) (B : ℕ)
    (h : target B s ≤ a.q) {k : ℕ} (hk : DG285.Plane.johnson a.q ≤ k) :
    (48504000000 : ℝ) * s * Real.logb 2 (Q a.f) ≤ min (k : ℝ) (Real.sqrt (Q a.f)) := by
  obtain ⟨_, htwo, hlog, _⟩ := target_bounds B hs
  have hq := htwo.trans h
  have hscale := hlog.trans (Nat.cast_le.mpr h)
  have room := (johnson_ceil hs hq (log_growth hs hq hscale)).1
  rw [choice_order]
  exact room.trans (min_le_min (Nat.cast_le.mpr hk) le_rfl)

/-- Prepare a promised input using a field in the requested scope and the
original circuit with its original input and gate counts. -/
noncomputable def prep (u : FieldScope) (hu : ∀ p, u = .powers p → p.Prime)
    (k : ℕ → ℕ) (B : ℕ) (hk : ∀ q ≥ B, DG285.Plane.johnson q ≤ k q ∧ k q ≤ q / 3)
    {n m : ℕ} (c : RawCircuit n m) : BuildInput := by
  have hs : 2 ≤ m + 2 := by omega
  let a := prepField B (m+2) hs u hu
  have h := target_le_prepField B (m+2) hs u hu
  have hcap := hk a.q ((target_bounds B hs).1.trans h)
  exact {
    n := n
    m := m
    s := m + 2
    c := c
    hs := hs
    hm := Nat.le_add_right _ _
    p := a.p
    hp := a.hp
    f := a.f
    monic := a.monic
    irr := ⟨a.irred⟩
    k := k a.q
    room := prepRoom a hs B h hcap.1
    upper := by rw [choice_order]; exact hcap.2
  }

theorem prep_atOrder (u : FieldScope) (hu : ∀ p, u = .powers p → p.Prime)
    (k : ℕ → ℕ) (B : ℕ) (hk : ∀ q ≥ B, DG285.Plane.johnson q ≤ k q ∧ k q ≤ q / 3)
    {n m : ℕ} (c : RawCircuit n m) : (prep u hu k B hk c).atOrder u k := by
  simp only [BuildInput.atOrder, prep, choice_order, true_and]
  cases u with
  | all => trivial
  | primes =>
    dsimp only
    rw [choice_degree]
    rfl
  | powers p => rfl

theorem prep_time (u : FieldScope) (hu : ∀ p, u = .powers p → p.Prime)
    {k : ℕ → ℕ} (cap : WordTime marks (fun q => marks (k q)))
    (B : ℕ) (hk : ∀ q ≥ B, DG285.Plane.johnson q ≤ k q ∧ k q ≤ q / 3)
    {n m : List Bool → ℕ} (c : ∀ x, RawCircuit (n x) (m x))
    (ht : WordTime id (fun x => circuitWord (c x))) :
    WordTime id (fun x => (prep u hu k B hk (c x)).word) := by
  have hs (x : List Bool) : 2 ≤ m x + 2 := by omega
  have size := (circuitWord_gateCount_time ht).add (WordTime.fixed id (marks 2))
  have setup : WordTime id (fun x => (prepField B (m x + 2) (hs x) u hu).word k) := by
    cases u with
    | all => exact WordTime.primeSetup B size hs cap
    | primes => exact WordTime.primeSetup B size hs cap
    | powers p =>
      letI : Fact p.Prime := ⟨hu p rfl⟩
      exact WordTime.powerSetup p B size hs cap
  refine (ht.pair (size.pair setup)).congr (fun _ => rfl) ?_
  intro x
  simp only [BuildInput.word, prep, FieldChoice.word, choice_degree, choice_order]

theorem prepare_input (u : FieldScope) (hu : ∀ p, u = .powers p → p.Prime)
    {k : ℕ → ℕ} (cap : WordTime marks (fun q => marks (k q)))
    (B : ℕ) (hk : ∀ q ≥ B, DG285.Plane.johnson q ≤ k q ∧ k q ≤ q / 3)
    {n m : List Bool → ℕ} (c : ∀ x, RawCircuit (n x) (m x))
    (ht : WordTime id (fun x => circuitWord (c x))) :
    ∃ f : List Bool → BuildInput, WordTime id (fun x => (f x).word) ∧
      ∀ x, (f x).atOrder u k ∧
        ∀ (P : (n m : ℕ) → RawCircuit n m → Prop),
          P (n x) (m x) (c x) → P (f x).n (f x).m (f x).c := by
  exact ⟨fun x => prep u hu k B hk (c x), prep_time u hu cap B hk c ht,
    fun x => ⟨prep_atOrder u hu k B hk (c x), fun _ h => h⟩⟩

#print axioms prep
#print axioms prep_atOrder
#print axioms prep_time
#print axioms prepare_input

end Andreev.Bit
