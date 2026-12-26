import Grid.TimeCircuitMachine

namespace Grid.TimeCircuit
open Grid.Complexity.CookTableau Grid.Complexity.Guard Grid.Complexity.Stream
variable {q a r : ℕ} {M : Machine q a r}

theorem Deterministic.accepting_stays (D : Deterministic M) (loops : M.acceptingLoops)
    {c : Config q a} (hc : c.state = M.accept) : D.step c = c := by
  obtain ⟨j, hj⟩ := loops (c.tape c.head)
  have he : M.step c c j := by
    unfold Machine.step
    simp [hj, hc, Motion.delta]
  exact (D.step_unique he).symm

theorem Deterministic.accepting_at_later (D : Deterministic M) (loops : M.acceptingLoops)
    (input : List (Fin a)) {t u : ℕ} (ht : t ≤ u)
    (ha : (D.execute input t).state = M.accept) :
    (D.execute input u).state = M.accept := by
  induction u with
  | zero =>
    have e : t = 0 := by omega
    simpa [e] using ha
  | succ u ih =>
    by_cases h : t ≤ u
    · change (D.step (D.execute input u)).state = M.accept
      rw [D.accepting_stays loops (ih h)]
      exact ih h
    · have e : t = u+1 := by omega
      exact e ▸ ha

theorem Deterministic.accepts_by (D : Deterministic M) (loops : M.acceptingLoops)
    (input : List (Fin a)) (T : ℕ) :
    (∃ t ≤ T, M.acceptsAt input t) ↔ M.acceptsAt input T := by
  constructor
  · rintro ⟨t, ht, ha⟩
    exact (D.run_acceptance input T).mpr (D.accepting_at_later loops input ht ((D.run_acceptance input t).mp ha))
  · exact fun h => ⟨T, le_rfl, h⟩

def clock (coefficient degree n : ℕ) : ℕ :=
  coefficient * (n + 1) ^ degree

theorem gate_count_bound (S n T : ℕ) :
    gateCount S (band n T) T + 4 ≤ (T+1) * band n T * (S*slots S + S + 7) := by
  have B : 1 ≤ band n T := by unfold band; omega
  have hT : 1 ≤ T + 1 := Nat.succ_pos _
  have both : 1 ≤ (T+1) * band n T := Nat.mul_pos hT B
  have hB : band n T ≤ (T+1) * band n T := by
    simpa using Nat.mul_le_mul_right (band n T) hT
  calc
    gateCount S (band n T) T + 4 = (T+1)*band n T*(S*slots S) + band n T*S + 7 := by
      unfold gateCount bodySize
      ring
    _ ≤ (T+1)*band n T*(S*slots S) + (T+1)*band n T*S + ((T+1)*band n T)*7 := by
      have ha := Nat.mul_le_mul_right S hB
      have hb : 7 ≤ ((T+1)*band n T)*7 := by simpa using Nat.mul_le_mul_right 7 both
      exact Nat.add_le_add (Nat.add_le_add le_rfl ha) hb
    _ = _ := by ring

/-- Fixed machine and clock parameters yield an explicit polynomial in the row length. -/
theorem polynomial_gate_count (S coefficient degree n : ℕ) :
    gateCount S (band n (clock coefficient degree n)) (clock coefficient degree n) + 4 ≤
      ((coefficient+1)*(2*coefficient+1)*(S*slots S+S+7)) * (n+1) ^ (2*degree+1) := by
  let T := clock coefficient degree n
  let p := n+1
  have hpos : 1 ≤ p := Nat.succ_pos _
  have hPow0 : 1 ≤ p ^ degree := by
    have := pow_le_pow_left (by decide : 0 ≤ (1 : ℕ)) hpos degree
    simpa using this
  have hPow : p ^ degree ≤ p ^ (degree + 1) :=
    pow_le_pow_right hpos (Nat.le_succ _)
  have hlo : p ≤ p ^ (degree+1) := by
    simpa using pow_le_pow_right hpos (show 1 ≤ degree+1 by omega)
  have ht : T+1 ≤ (coefficient+1)*p^degree := by
    change coefficient * p^degree + 1 ≤ _
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have hB : band n T ≤ (2*coefficient+1)*p^(degree+1) := by
    change n+2*(coefficient*p^degree)+1 ≤ _
    rw [Nat.add_mul, Nat.one_mul]
    have h := Nat.mul_le_mul_left (2*coefficient) hPow
    change p ≤ p ^ (degree+1) at hlo
    calc
      n + 2 * (coefficient * p^degree) + 1 = 2*coefficient*p^degree + p := by ring
      _ ≤ _ := Nat.add_le_add h hlo
  apply (gate_count_bound S n T).trans
  change _ ≤ ((coefficient+1)*(2*coefficient+1)*(S*slots S+S+7)) * p ^ (2*degree+1)
  apply (Nat.mul_le_mul_right (S*slots S+S+7) (Nat.mul_le_mul ht hB)).trans
  rw [show 2*degree+1=degree+(degree+1) by omega, pow_add]
  exact le_of_eq (by ring)

/-- A fixed one-tape decider with a polynomial clock, using the same acceptance
semantics as the Cook tableau. Inputs are explicitly encoded as tape symbols. -/
structure PolynomialDecider (L : List Bool → Prop) where
  machine : Machine q a r
  deterministic : Deterministic machine
  stutters : machine.acceptingLoops
  encode : Bool → Fin a
  coefficient : ℕ
  degree : ℕ
  decides : ∀ x, L x ↔ ∃ t ≤ clock coefficient degree x.length,
    machine.acceptsAt (x.map encode) t

theorem polynomial_decider_reduction {L : List Bool → Prop}
    (P : PolynomialDecider (q := q) (a := a) (r := r) L) (x : List Bool) (b : Bool) :
    let y := x.map P.encode
    let T := clock P.coefficient P.degree y.length
    let m := gateCount (alphabetSize q a) (band y.length T) T
    ∃ C : Circuit m,
      realizes (m+3) (if b then 2 else 1) (if b then 1 else 2) 3 (m+4)
        (recordsCircuit b C) (L x) ∧
      m+4 ≤ ((P.coefficient+1)*(2*P.coefficient+1)*
          (alphabetSize q a * slots (alphabetSize q a)+alphabetSize q a+7)) *
        (y.length+1)^(2*P.degree+1) := by
  let y := x.map P.encode
  let T := clock P.coefficient P.degree y.length
  let m := gateCount (alphabetSize q a) (band y.length T) T
  have he := deterministic_recognition P.deterministic y T b
  dsimp only at he
  have equiv : L x ↔ P.machine.acceptsAt y T := by
    have have_clock : (∃ t ≤ clock P.coefficient P.degree y.length,
          P.machine.acceptsAt y t) ↔ P.machine.acceptsAt y T :=
      P.deterministic.accepts_by P.stutters y T
    have d : L x ↔ ∃ t ≤ clock P.coefficient P.degree y.length, P.machine.acceptsAt y t := by
      simpa [y] using P.decides x
    exact d.trans have_clock
  rw [← equiv] at he
  have res : ∃ C : Circuit m,
      realizes (m+3) (if b then 2 else 1) (if b then 1 else 2) 3 (m+4)
        (recordsCircuit b C) (L x) ∧
      m+4 ≤ ((P.coefficient+1)*(2*P.coefficient+1)*
          (alphabetSize q a * slots (alphabetSize q a)+alphabetSize q a+7)) *
        (y.length+1)^(2*P.degree+1) :=
    ⟨P.deterministic.realizingCircuit y T, he, polynomial_gate_count _ _ _ _⟩
  exact res

end Grid.TimeCircuit
