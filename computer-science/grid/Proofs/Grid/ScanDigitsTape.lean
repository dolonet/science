import Grid.Boundary
import Mathlib.Data.List.Join
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Size

/-! A row-major point tape. Each coordinate has a fixed-width, most-significant-bit
first representation. The same layout is used for points from every input list. -/
namespace Grid.ScanDigits

abbrev Point (d : ℕ) := Fin d → ℤ

/-- At least one data bit is occupied even when the magnitude bound is zero. -/
def width (N : ℕ) := max 1 N.size

theorem width_pos (N : ℕ) : 0 < width N :=
  lt_of_lt_of_le Nat.zero_lt_one (le_max_left ..)

theorem width_eq_size {N : ℕ} (hN : 0 < N) : width N = N.size :=
  max_eq_right (Nat.size_pos.mpr hN)

def encode : ℕ → ℕ → List Bool
  | 0, _ => []
  | w + 1, x => encode w (x / 2) ++ [decide (x % 2 = 1)]

@[simp] theorem encode_length (w x : ℕ) : (encode w x).length = w := by
  induction w generalizing x with
  | zero => rfl
  | succ w ih => simp [encode, ih]

def shiftBit (a : ℕ) (b : Bool) : ℕ := 2 * a + b.toNat

def decode (l : List Bool) : ℕ := l.foldl shiftBit 0

theorem decode_encode {w x : ℕ} (h : x < 2 ^ w) : decode (encode w x) = x := by
  induction w generalizing x with
  | zero =>
    have : x = 0 := by simpa using h
    subst x
    rfl
  | succ w ih =>
    rw [pow_succ] at h
    have hh := ih (x := x / 2) (by omega)
    rw [encode, decode, List.foldl_append]
    change shiftBit (decode (encode w (x / 2))) (decide (x % 2 = 1)) = x
    rw [hh]
    by_cases hbit : x % 2 = 1 <;> simp [shiftBit, hbit, Bool.toNat] <;> omega

theorem join_length_uniform {α : Type} (L : List (List α)) (w : ℕ)
    (h : ∀ l ∈ L, l.length = w) : L.join.length = L.length * w := by
  induction L with
  | nil => simp
  | cons l L ih =>
    rw [List.join, List.length_append, h l (by simp), ih (fun l hl => h l (by simp [hl]))]
    simp [Nat.succ_mul, Nat.add_comm]

theorem join_field {α : Type} (L : List (List α)) (w : ℕ)
    (h : ∀ l ∈ L, l.length = w) (j : Fin L.length) :
    (L.join.drop (j.val * w)).take w = L.get j := by
  induction L with
  | nil => exact Fin.elim0 j
  | cons l L ih =>
    refine Fin.cases ?_ (fun i => ?_) j
    · simp [← h l (by simp : l ∈ l :: L)]
    · have htail : ∀ a ∈ L, a.length = w := fun a ha => h a (by simp [ha])
      have hlen : l.length = w := h l (by simp)
      have hoff : i.succ.val * w = l.length + i.val * w := by
        simp [Nat.succ_mul, hlen, Nat.add_comm]
      rw [hoff, List.join, List.drop_append_eq_append_drop]
      rw [List.drop_eq_nil_of_le (Nat.le_add_right ..), List.nil_append]
      simpa using ih htail i

def rowBits {d : ℕ} (w : ℕ) (p : Point d) : List Bool :=
  (List.ofFn fun i => encode w (p i).toNat).join

@[simp] theorem rowBits_length {d : ℕ} (w : ℕ) (p : Point d) :
    (rowBits w p).length = d * w := by
  unfold rowBits
  rw [join_length_uniform, List.length_ofFn]
  intro l hl
  obtain ⟨i, rfl⟩ := (List.mem_ofFn _ _).mp hl
  exact encode_length ..

def pointBits {d m : ℕ} (N : ℕ) (p : Fin m → Point d) : List Bool :=
  (List.ofFn fun r => rowBits (width N) (p r)).join

@[simp] theorem pointBits_length {d m : ℕ} (N : ℕ) (p : Fin m → Point d) :
    (pointBits N p).length = m * (d * width N) := by
  unfold pointBits
  rw [join_length_uniform, List.length_ofFn]
  intro l hl
  obtain ⟨i, rfl⟩ := (List.mem_ofFn _ _).mp hl
  exact rowBits_length ..

def offset {d m : ℕ} (N : ℕ) (r : Fin m) (i : Fin d) : ℕ :=
  r.val * (d * width N) + i.val * width N

theorem offset_bound {d m : ℕ} (N : ℕ) (r : Fin m) (i : Fin d) :
    offset N r i + width N ≤ m * (d * width N) := by
  unfold offset
  have hc := Nat.mul_le_mul_right (width N) (Nat.succ_le_of_lt i.isLt)
  have hr := Nat.mul_le_mul_right (d * width N) (Nat.succ_le_of_lt r.isLt)
  rw [Nat.succ_mul] at hc hr
  omega

theorem pointBits_field {d m : ℕ} (N : ℕ) (p : Fin m → Point d) (r : Fin m) (i : Fin d) :
    ((pointBits N p).drop (offset N r i)).take (width N) =
      encode (width N) (p r i).toNat := by
  have hrow : ((pointBits N p).drop (r.val * (d * width N))).take (d * width N) =
      rowBits (width N) (p r) := by
    unfold pointBits
    let L := List.ofFn fun j => rowBits (width N) (p j)
    have h : ∀ l ∈ L, l.length = d * width N := by
      intro l hl
      obtain ⟨j, rfl⟩ := (List.mem_ofFn _ _).mp hl
      exact rowBits_length ..
    simpa [L, List.get_ofFn] using
      join_field L (d * width N) h (Fin.cast (by simp [L]) r)
  have hcoord : ((rowBits (width N) (p r)).drop (i.val * width N)).take (width N) =
      encode (width N) (p r i).toNat := by
    unfold rowBits
    let L := List.ofFn fun j => encode (width N) (p r j).toNat
    have h : ∀ l ∈ L, l.length = width N := by
      intro l hl
      obtain ⟨j, rfl⟩ := (List.mem_ofFn _ _).mp hl
      exact encode_length ..
    simpa [L, List.get_ofFn] using
      join_field L (width N) h (Fin.cast (by simp [L]) i)
  rw [← hrow] at hcoord
  have hc := Nat.mul_le_mul_right (width N) (Nat.succ_le_of_lt i.isLt)
  rw [Nat.succ_mul] at hc
  rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega), List.drop_drop] at hcoord
  simpa [offset, Nat.add_comm] using hcoord

theorem screen_side_bound {d : ℕ} {n : Point d} (hn : ∀ i, 1 ≤ n i) (i : Fin d) :
    (n i).toNat ≤ (screen n).card := by
  rw [screen_card, ← area_volume n i]
  have h : 0 < area n i := by
    unfold area
    exact Finset.prod_pos fun j _ => Int.lt_toNat.mpr (by simpa using hn j)
  exact Nat.le_mul_of_pos_right _ h

theorem screen_coordinate_bound {d : ℕ} {n p : Point d}
    (hn : ∀ i, 1 ≤ n i) (hp : p ∈ screen n) (i : Fin d) :
    0 ≤ p i ∧ p i ≤ ((screen n).card : ℤ) := by
  obtain ⟨hpos, hu⟩ := mem_screen.mp hp i
  have hn0 : 0 ≤ n i := le_trans (by decide : (0 : ℤ) ≤ 1) (hn i)
  have h := Int.ofNat_le.mpr (screen_side_bound hn i)
  rw [Int.toNat_of_nonneg hn0] at h
  exact ⟨by omega, hu.trans h⟩

end Grid.ScanDigits
