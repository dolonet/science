import Grid.ScanExecute

/-! Polynomially many visits. Charge the loop over all cell pairs before
filtering or merging displacements. The depth depends on the program alone. -/
namespace Grid.Scan
open Finset
open Isolation (Term)
variable {G : Type} [AddCommGroup G] [DecidableEq G]
variable {X : Finset G} {D : Finset (Term G)}

def Program.depth : Program → ℕ
  | .check _ _ | .compare _ _ => 1
  | .both p q | .either p q => max p.depth q.depth + 1
  | .cells _ p | .shifts _ p | .chooseA p | .chooseB p
  | .rows _ _ p | .inner _ _ p => p.depth + 1

def Program.visits (r : Frame X D) : Program → ℕ
  | .check _ _ | .compare _ _ => 1
  | .both p q | .either p q => 1 + p.visits r + q.visits r
  | .cells _ p => 1 + ∑ x : ↥X, p.visits {r with x := some x}
  | .shifts _ p => 1 + ∑ z : Offset X, p.visits {r with z := some z}
  | .chooseA p => 1 + ∑ a : ↥D, p.visits {r with a := some a}
  | .chooseB p => 1 + ∑ b : ↥D, p.visits {r with b := some b}
  | .rows _ s p => 1 + ∑ t ∈ rowsAt r s, p.visits {r with t := t}
  | .inner _ s p => 1 + ∑ u ∈ rowsAt r s, p.visits {r with u := u}

def fan (X : Finset G) (D : Finset (Term G)) :=
  X.card * X.card + X.card + D.card + 3

theorem call_bound {α : Type} (V : Finset α) (hV : V.card + 1 ≤ fan X D)
    (f : α → Frame X D) (p : Program)
    (h : ∀ r : Frame X D, p.visits r ≤ fan X D ^ p.depth) :
    1 + ∑ a ∈ V, p.visits (f a) ≤ fan X D ^ (p.depth + 1) := by
  have hzero := Nat.zero_le (X.card * X.card)
  have ht := sum_le_card_nsmul V (fun a => p.visits (f a)) (fan X D ^ p.depth)
    (fun a _ => h (f a))
  rw [smul_eq_mul] at ht
  have he := Nat.mul_le_mul_right (fan X D ^ p.depth) hV
  rw [add_mul,one_mul,mul_comm (fan X D),← pow_succ] at he
  have := Nat.one_le_pow p.depth (fan X D) (by unfold fan; omega)
  omega

theorem branch_bound {n a b i j : ℕ} (hn : 3 ≤ n) (ha : a ≤ n^i) (hb : b ≤ n^j) :
    1+a+b ≤ n^(max i j + 1) := by
  have hl := ha.trans (Nat.pow_le_pow_right (by omega) (le_max_left i j))
  have hr := hb.trans (Nat.pow_le_pow_right (by omega) (le_max_right i j))
  have := Nat.one_le_pow (max i j) n (by omega)
  rw [pow_succ]
  exact le_trans (by omega) (Nat.mul_le_mul_left _ hn)

theorem visit_bound (p : Program) (r : Frame X D) :
    p.visits r ≤ fan X D ^ p.depth := by
  have hzero := Nat.zero_le (X.card * X.card)
  induction p generalizing r with
  | check _ _ | compare _ _ => simp [Program.visits,Program.depth,fan]
  | both _ _ a b | either _ _ a b =>
    exact branch_bound (by unfold fan; omega) (a r) (b r)
  | cells _ p ih =>
    exact call_bound univ (by simp [fan]; omega) (fun x => {r with x := some x}) p ih
  | shifts _ p ih =>
    exact call_bound univ (by simp [fan,Offset]; omega) (fun z => {r with z := some z}) p ih
  | chooseA p ih =>
    exact call_bound univ (by simp [fan]; omega) (fun a => {r with a := some a}) p ih
  | chooseB p ih =>
    exact call_bound univ (by simp [fan]; omega) (fun b => {r with b := some b}) p ih
  | rows _ s p ih =>
    apply call_bound (rowsAt r s) _ (fun t => {r with t := t}) p ih
    have := row_bound r s
    rw [pow_two] at this
    unfold fan
    omega
  | inner _ s p ih =>
    apply call_bound (rowsAt r s) _ (fun u => {r with u := u}) p ih
    have := row_bound r s
    rw [pow_two] at this
    unfold fan
    omega

end Grid.Scan
