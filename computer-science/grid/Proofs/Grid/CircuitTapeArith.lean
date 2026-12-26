import Grid.ScanDigitsSpace

/-! Arithmetic work registers for bit-tape schedules. Multiplication and
division can be run with additions, truncated subtractions and comparisons.
The bounds below concern intermediate values as well as output values. -/
namespace Grid.CircuitTape

def addRepeated (a : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | j + 1, acc => addRepeated a j (acc + a)

theorem addRepeated_spec (a j acc : ℕ) : addRepeated a j acc = acc + a*j := by
  induction j generalizing acc with
  | zero => simp [addRepeated]
  | succ j ih => simp [addRepeated, ih, Nat.mul_succ, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

theorem multiply_registers {U a b : ℕ} (h : a*b ≤ U) (ha : a ≤ U) (hb : b ≤ U)
    (j : ℕ) (hj : j ≤ b) :
    a.size ≤ U.size ∧ b.size ≤ U.size ∧ j.size ≤ U.size ∧
      (addRepeated a j 0).size ≤ U.size := by
  rw [addRepeated_spec, zero_add]
  exact ⟨Nat.size_le_size ha, Nat.size_le_size hb, Nat.size_le_size (hj.trans hb),
    Nat.size_le_size ((Nat.mul_le_mul_left a hj).trans h)⟩

def divideLoop (d : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, left, quo => (quo, left)
  | j+1, left, quo =>
    if d ≤ left then divideLoop d j (left-d) (quo+1) else (quo, left)

theorem divideLoop_spec {d : ℕ} (hd : 0 < d) (fuel left quo : ℕ) (hf : left ≤ fuel) :
    let a := divideLoop d fuel left quo
    a.1 * d + a.2 = quo*d+left ∧ a.2 < d := by
  induction fuel generalizing left quo with
  | zero =>
    have : left = 0 := by omega
    subst left
    exact ⟨rfl, hd⟩
  | succ j ih =>
    rw [divideLoop]
    split
    · rename_i h
      have hh := ih (left-d) (quo+1) (by omega)
      dsimp only at hh ⊢
      rw [hh.1, Nat.add_mul, one_mul]
      exact ⟨by omega, hh.2⟩
    · rename_i h
      exact ⟨rfl, by omega⟩

theorem division_registers {U d left quo : ℕ}
    (hd : 0 < d) (h : quo*d+left ≤ U) (hdU : d ≤ U) :
    d.size ≤ U.size ∧ left.size ≤ U.size ∧ quo.size ≤ U.size ∧
      ∀ j ≤ left, (divideLoop d j left quo).1.size ≤ U.size ∧
        (divideLoop d j left quo).2.size ≤ U.size := by
  have B (j l q : ℕ) (h : q*d+l ≤ U) :
      let a := divideLoop d j l q
      a.1*d+a.2 ≤ U := by
    induction j generalizing l q with
    | zero => exact h
    | succ j ih =>
      rw [divideLoop]
      split
      · rename_i he
        apply ih
        rw [Nat.add_mul, one_mul]
        omega
      · exact h
  have fit (l q : ℕ) (h : q*d+l ≤ U) : q.size ≤ U.size ∧ l.size ≤ U.size := by
    have hq : q ≤ q*d := Nat.le_mul_of_pos_right _ hd
    exact ⟨Nat.size_le_size (by omega), Nat.size_le_size (by omega)⟩
  refine ⟨Nat.size_le_size hdU, (fit left quo h).2, (fit left quo h).1, ?_⟩
  intro j _
  exact fit _ _ (B j left quo h)

theorem divide_exact (x d : ℕ) (hd : 0 < d) :
    divideLoop d x x 0 = (x/d, x%d) := by
  obtain ⟨hs, hr⟩ := divideLoop_spec hd x x 0 le_rfl
  simp only [zero_mul, zero_add] at hs
  have he : x = (divideLoop d x x 0).2 + d * (divideLoop d x x 0).1 := by
    simpa [Nat.add_comm, Nat.mul_comm] using hs.symm
  apply Prod.ext
  · change (divideLoop d x x 0).1 = x/d
    conv_rhs => rw [he, Nat.add_mul_div_left _ _ hd, Nat.div_eq_of_lt hr, zero_add]
  · change (divideLoop d x x 0).2 = x%d
    conv_rhs => rw [he, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]

/-- Word digits are presented low-order first to the ripple operations. -/
def littleValue : List Bool → ℕ
  | [] => 0
  | x :: xs => x.toNat + 2 * littleValue xs

def rippleAdd : List Bool → List Bool → Bool → List Bool × Bool
  | x :: xs, y :: ys, carry =>
    let v := x.toNat + y.toNat + carry.toNat
    let r := rippleAdd xs ys (decide (2 ≤ v))
    (decide (v % 2 = 1) :: r.1, r.2)
  | _, _, carry => ([], carry)

theorem rippleAdd_spec (a b : List Bool) (carry : Bool) (h : a.length = b.length) :
    let r := rippleAdd a b carry
    r.1.length = a.length ∧
      littleValue r.1 + (2^a.length) * r.2.toNat =
        littleValue a + littleValue b + carry.toNat := by
  induction a generalizing b carry with
  | nil =>
    cases b with
    | nil => simp [rippleAdd, littleValue]
    | cons b bs => simp at h
  | cons a as ih =>
    cases b with
    | nil => simp at h
    | cons b bs =>
      have he : as.length = bs.length := by simpa using h
      let v := a.toNat + b.toNat + carry.toNat
      let c := decide (2 ≤ v)
      obtain ⟨hl, hv⟩ := ih bs c he
      have hbit : (decide (v % 2 = 1)).toNat + 2 * c.toNat = v := by
        cases a <;> cases b <;> cases carry <;> decide
      change (decide (v % 2 = 1) :: (rippleAdd as bs c).1).length = (a::as).length ∧ _
      refine ⟨by simp [hl], ?_⟩
      change (decide (v % 2 = 1)).toNat + 2 * littleValue (rippleAdd as bs c).1 +
        2^(as.length+1) * (rippleAdd as bs c).2.toNat =
        (a.toNat + 2 * littleValue as) + (b.toNat + 2 * littleValue bs) + carry.toNat
      rw [pow_succ, Nat.mul_right_comm]
      dsimp only [v] at hbit ⊢
      omega


theorem littleValue_lt (l : List Bool) : littleValue l < 2 ^ l.length := by
  induction l with
  | nil => decide
  | cons a l ih =>
    rw [List.length_cons, pow_succ]
    have ha : a.toNat ≤ 1 := by cases a <;> decide
    simp only [littleValue]
    omega

theorem littleValue_complement (l : List Bool) :
    littleValue (l.map Bool.not) + littleValue l + 1 = 2 ^ l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.length_cons, pow_succ]
    cases a <;> simp [littleValue, Bool.toNat] <;> omega

/-- Two input cursors, one output cursor and one carry suffice for the
ripple pass. The output tape is an already reserved word. -/
def ripplePut {σ : Type} (put : σ → Bool → σ) :
    List Bool → List Bool → Bool → σ → σ × Bool
  | a :: as, b :: bs, carry, s =>
    let v := a.toNat + b.toNat + carry.toNat
    ripplePut put as bs (decide (2 ≤ v)) (put s (decide (v % 2 = 1)))
  | _, _, c, s => (s, c)

theorem ripplePut_spec {σ : Type} (put : σ → Bool → σ)
    (a b : List Bool) (c : Bool) (s : σ) :
    ripplePut put a b c s =
      ((rippleAdd a b c).1.foldl put s, (rippleAdd a b c).2) := by
  induction a generalizing b c s with
  | nil => cases b <;> rfl
  | cons a as ih => cases b <;> simp [ripplePut, rippleAdd, ih]

/-- At fixed width, subtract by complementing the second digit at each
read and starting with carry one. For a nonnegative difference the low
word is exact and the carry is one. -/
theorem ripple_subtract (a b : List Bool) (hlen : a.length = b.length)
    (h : littleValue b ≤ littleValue a) :
    let r := rippleAdd a (b.map Bool.not) true
    littleValue r.1 = littleValue a - littleValue b ∧ r.2 = true := by
  have he : a.length = (b.map Bool.not).length := by simpa
  obtain ⟨hl, hv⟩ := rippleAdd_spec a (b.map Bool.not) true he
  have hc := littleValue_complement b
  rw [← hlen] at hc
  change _ ∧ _
  have hb := littleValue_lt (rippleAdd a (b.map Bool.not) true).1
  rw [hl] at hb
  by_cases ht : (rippleAdd a (b.map Bool.not) true).2 = true
  · rw [ht] at hv
    change littleValue (rippleAdd a (b.map Bool.not) true).1 + 2 ^ a.length * 1 =
      littleValue a + littleValue (b.map Bool.not) + 1 at hv
    rw [mul_one] at hv
    exact ⟨by omega, ht⟩
  · have hf : (rippleAdd a (b.map Bool.not) true).2 = false :=
      Bool.eq_false_of_not_eq_true ht
    rw [hf] at hv
    change littleValue (rippleAdd a (b.map Bool.not) true).1 + 2 ^ a.length * 0 =
      littleValue a + littleValue (b.map Bool.not) + 1 at hv
    rw [mul_zero, add_zero] at hv
    omega

end Grid.CircuitTape
