import OddAxis
import LaneChildSite
import WrittenRoot
import ScaleRange

namespace Andreev.OddPack

open Andreev.Bit

variable {F : Type} [Field F] {θ : F} {s d H T p : ℕ}

abbrev Place (s d : ℕ) := Fin s ⊕ PackSite d
abbrev Offset := Fin 64 × Fin 2 × Bool × Fin 2

def block (s d : ℕ) : PackSite d ↪ Place s d := ⟨Sum.inr, fun _ _ e => Sum.inr.inj e⟩

def start (H : ℕ) := 128*H

def coord (H : ℕ) (u : PackSite d) := start H + u.1.val%H + H*u.2.val

def location (H : ℕ) (θ : F) (u : PackSite d) : F :=
  (coord H u : F) + θ*(u.1.val/H : ℕ)

def address (H : ℕ) (θ : F) : Place s d → F
  | .inl i => 3*(start H : F) - 1 - location H θ (rootSite d i.val)
  | .inr u => location H θ u

theorem coord_range (hH : 0 < H) (u : PackSite d) :
    start H ≤ coord H u ∧ coord H u < start H + 64*H := by
  have a := Nat.mod_lt u.1.val hH
  have b := Nat.mul_le_mul_left H (show u.2.val ≤ 63 by omega)
  unfold coord
  have c := Nat.zero_le (H*u.2.val)
  omega

theorem location_injective [CharP F p] (axis : Axis T θ)
    (hH : 0 < H) (size : 2^d = H*T) (small : T ≤ H) (room : 32*start H < p) :
    Function.Injective (location (d := d) H θ) := by
  intro u v eq
  have hu : u.1.val / H < T := (Nat.div_lt_iff_lt_mul hH).mpr
    (by rw [Nat.mul_comm,← size];exact u.1.isLt)
  have hv : v.1.val / H < T := (Nat.div_lt_iff_lt_mul hH).mpr
    (by rw [Nat.mul_comm,← size];exact v.1.isLt)
  have e := axis.compare (coord H u) (u.1.val/H : ℕ) (coord H v) (v.1.val/H : ℕ)
    (by simpa only [Int.cast_natCast] using eq)
  simp only [Int.cast_natCast] at e
  have cu := coord_range hH u
  have cv := coord_range hH v
  unfold start at room cu cv
  have nu := Nat.zero_le (u.1.val/H)
  have nv := Nat.zero_le (v.1.val/H)
  have high : u.1.val/H = v.1.val/H := by
    rcases e.2 with h|h
    · omega
    · exact below_cast (p := p) (by omega) (by omega) h
  have low := below_cast (p := p) (by omega) (by omega) e.1
  unfold coord at low
  have pair : u.1.val%H + H*u.2.val = v.1.val%H + H*v.2.val := by omega
  have hu' := Nat.mod_lt u.1.val hH
  have hv' := Nat.mod_lt v.1.val hH
  have lvl := congrArg (· / H) pair
  simp only [Nat.add_mul_div_left _ _ hH, Nat.div_eq_of_lt hu', Nat.div_eq_of_lt hv',
    zero_add] at lvl
  have key := Nat.mod_add_div u.1.val H
  have key' := Nat.mod_add_div v.1.val H
  rw [high] at key
  rw [lvl] at pair
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext lvl)

#print axioms coord_range
#print axioms location_injective

end Andreev.OddPack
