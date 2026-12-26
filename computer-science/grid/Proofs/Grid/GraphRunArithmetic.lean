import Grid.GraphRunWord

/-! Compact arithmetic with a decreasing binary counter. The repeated
addition and subtraction schedules are polynomial on the graph words,
whose width is logarithmic in the source length. -/
namespace Grid.LogGraph.Run
open Grid.CircuitTape

def one {w : ℕ} (h : 0 < w) : Word w :=
  ⟨1,by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt h)
    rw [pow_succ]
    have := Nat.two_pow_pos j
    omega⟩

def addTimes {w : ℕ} (a : Word w) : (j : ℕ) → (s : Word w) →
    s.val+a.val*j < 2^w → j < 2^w → Word w
  | 0, s, _, _ => s
  | j+1, s, h, hj =>
    let t := add s a (by
      rw [Nat.mul_succ,← Nat.add_assoc] at h
      exact (Nat.add_le_add_right (Nat.le_add_right s.val (a.val*j)) a.val).trans_lt h)
    addTimes a j t (by
      change (add s a _).val + a.val*j < 2^w
      rw [add_value]
      rw [Nat.mul_succ] at h
      omega) ((Nat.lt_succ_self _).trans hj)

theorem addTimes_value {w : ℕ} (a : Word w) (j : ℕ) (s : Word w)
    (h : s.val+a.val*j < 2^w) (hj : j < 2^w) :
    (addTimes a j s h hj).val = s.val+a.val*j := by
  induction j generalizing s with
  | zero => simp [addTimes]
  | succ j ih =>
    rw [addTimes,ih,add_value,Nat.mul_succ]
    omega

def mul {w : ℕ} (a b : Word w) (h : a.val*b.val < 2^w) : Word w :=
  addTimes a b.val (zero w) (by simpa only [zero,zero_add] using h) b.isLt

@[simp] theorem mul_value {w : ℕ} (a b : Word w) (h : a.val*b.val < 2^w) :
    (mul a b h).val = a.val*b.val := by simp [mul,addTimes_value,zero]

/-- The state consists of the divisor, loop counter, current quotient
and current remainder. The invariant certifies every reachable addition. -/
def takeAway {w : ℕ} (hw : 0 < w) (d : Word w) (hd : 0 < d.val) :
    (j : ℕ) → (q r : Word w) → q.val*d.val+r.val < 2^w → j < 2^w → Word w × Word w
  | 0, q, r, _, _ => (q,r)
  | j+1, q, r, h, hj =>
    if hlt : less r d = true then (q,r)
    else
      have hd' : d.val ≤ r.val := by
        have hno : ¬r.val < d.val := fun h => hlt ((less_true r d).mpr h)
        omega
      let q' := add q (one hw) (by
        have hq := Nat.le_mul_of_pos_right q.val hd
        have h' : (one hw).val = 1 := rfl
        omega)
      let r' := sub r d hd'
      takeAway hw d hd j q' r' (by
        rw [add_value,sub_value]
        change (q.val+1)*d.val+(r.val-d.val) < 2^w
        rw [Nat.add_mul,one_mul]
        omega) ((Nat.lt_succ_self _).trans hj)

theorem takeAway_value {w : ℕ} (hw : 0 < w) (d : Word w) (hd : 0 < d.val)
    (j : ℕ) (q r : Word w) (h : q.val*d.val+r.val < 2^w) (hj : j < 2^w) :
    let a := takeAway hw d hd j q r h hj
    (a.1.val,a.2.val) = divideLoop d.val j r.val q.val := by
  induction j generalizing q r with
  | zero => rfl
  | succ j ih =>
    simp only [takeAway,divideLoop]
    split
    · rename_i hlt
      have hl := (less_true r d).mp hlt
      rw [if_neg (by omega)]
    · rename_i hlt
      have hl : d.val ≤ r.val := by
        have hno : ¬r.val < d.val := fun h => hlt ((less_true r d).mpr h)
        omega
      rw [if_pos hl,ih,add_value,sub_value]
      rfl

def divMod {w : ℕ} (hw : 0 < w) (x d : Word w) (hd : 0 < d.val) : Word w × Word w :=
  takeAway hw d hd x.val (zero w) x (by simp [zero, x.isLt]) x.isLt

theorem divMod_value {w : ℕ} (hw : 0 < w) (x d : Word w) (hd : 0 < d.val) :
    ((divMod hw x d hd).1.val,(divMod hw x d hd).2.val) = (x.val/d.val,x.val%d.val) := by
  rw [divMod,takeAway_value]
  exact divide_exact x.val d.val hd

@[simp] theorem divMod_quot {w : ℕ} (hw : 0 < w) (x d : Word w) (hd : 0 < d.val) :
    (divMod hw x d hd).1.val = x.val/d.val := congrArg Prod.fst (divMod_value hw x d hd)

@[simp] theorem divMod_rem {w : ℕ} (hw : 0 < w) (x d : Word w) (hd : 0 < d.val) :
    (divMod hw x d hd).2.val = x.val%d.val := congrArg Prod.snd (divMod_value hw x d hd)

def power {w : ℕ} (b : Word w) : (j : ℕ) → (a : Word w) →
    a.val*b.val^j < 2^w → j < 2^w → Word w
  | 0, a, _, _ => a
  | j+1, a, h, hj =>
    if hb : b.val = 0 then zero w
    else
      let t := mul a b (by
        have hp : 1 ≤ b.val^j := Nat.one_le_pow _ _ (by omega)
        rw [pow_succ,Nat.mul_comm (b.val^j),← Nat.mul_assoc] at h
        exact (Nat.le_mul_of_pos_right (a.val*b.val) hp).trans_lt h)
      power b j t (by
        change (mul a b _).val * b.val^j < 2^w
        rw [mul_value,pow_succ,Nat.mul_comm (b.val^j),← Nat.mul_assoc] at *
        exact h) ((Nat.lt_succ_self _).trans hj)

theorem power_value {w : ℕ} (b : Word w) (j : ℕ) (a : Word w)
    (h : a.val*b.val^j < 2^w) (hj : j < 2^w) : (power b j a h hj).val = a.val*b.val^j := by
  induction j generalizing a with
  | zero => simp [power]
  | succ j ih =>
    rw [power]
    split
    · rename_i hb
      simp [zero,hb,pow_succ]
    · rw [ih,mul_value,pow_succ,Nat.mul_comm (b.val^j),← Nat.mul_assoc]

end Grid.LogGraph.Run
