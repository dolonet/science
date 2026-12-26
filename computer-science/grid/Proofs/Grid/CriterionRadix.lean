import Grid.Criterion
import Grid.ComplexityShiftList

/-! Mixed-radix encoding on products of intervals with lower endpoint one.
A failed digit contributes zero. The array is used only after validation.
Each axis pays two comparisons, Boolean gates, a conditional, subtraction,
conversion to an unsigned digit, multiplication and addition. -/
namespace Grid.Criterion
open Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {u v w : V ι}

def digit (u v : V ι) (i : ι) := 1 ≤ v i ∧ v i ≤ u i
def radix (u v : V ι) : List ι → Bool × ℕ × ℕ
  | [] => (true,0,1)
  | i::l =>
    let r := radix u v l
    let ok := decide (1 ≤ v i ∧ v i ≤ u i)
    (ok && r.1,if ok then (u i).toNat*r.2.1+(v i-1).toNat else 0,r.2.2+10)

theorem radix_spec (u v : V ι) (l : List ι) :
    ((radix u v l).1 = true ↔ ∀ i ∈ l, digit u v i) ∧
    (radix u v l).2.2 = 1+10*l.length := by
  induction l with
  | nil => simp [radix]
  | cons i l ih =>
    simp only [radix,Bool.and_eq_true,decide_eq_true_eq,List.forall_mem_cons,digit,
      ih.1,ih.2,List.length_cons]
    exact ⟨trivial,by omega⟩

theorem radix_lt (h : v ∈ screen u) (l : List ι) :
    (radix u v l).2.1 < (l.map (fun i => (u i).toNat)).prod := by
  induction l with
  | nil => exact Nat.zero_lt_one
  | cons i l ih =>
    have hv := mem_screen.mp h i
    have ea := Int.toNat_of_nonneg (show 0 ≤ v i-1 by omega)
    have eu := Int.toNat_of_nonneg (show 0 ≤ u i by omega)
    simp only [radix,decide_eq_true_eq,if_pos hv,List.map_cons,List.prod_cons]
    have hm := Nat.mul_le_mul_left (u i).toNat (Nat.succ_le_of_lt ih)
    rw [Nat.mul_succ] at hm
    omega

theorem radix_unique (hv : v ∈ screen u) (hw : w ∈ screen u) (l : List ι)
    (e : (radix u v l).2.1 = (radix u w l).2.1) : ∀ i ∈ l, v i=w i := by
  induction l with
  | nil => simp
  | cons i l ih =>
    have a := mem_screen.mp hv i
    have b := mem_screen.mp hw i
    have ea := Int.toNat_of_nonneg (show 0 ≤ v i-1 by omega)
    have eb := Int.toNat_of_nonneg (show 0 ≤ w i-1 by omega)
    have eu := Int.toNat_of_nonneg (show 0 ≤ u i by omega)
    simp only [radix,decide_eq_true_eq,if_pos a,if_pos b] at e
    have eq : (radix u v l).2.1 = (radix u w l).2.1 := by
      rcases lt_trichotomy (radix u v l).2.1 (radix u w l).2.1 with h|h|h
      · have hm := Nat.mul_le_mul_left (u i).toNat (Nat.succ_le_of_lt h)
        rw [Nat.mul_succ] at hm
        omega
      · exact h
      · have hm := Nat.mul_le_mul_left (u i).toNat (Nat.succ_le_of_lt h)
        rw [Nat.mul_succ] at hm
        omega
    rw [eq] at e
    simp only [List.forall_mem_cons]
    exact ⟨by omega,ih eq⟩

noncomputable def index (u v : V ι) := (radix u v univ.toList).2.1

theorem index_lt (h : v ∈ screen u) : index u v < volume u := by
  have hm := radix_lt h univ.toList
  rw [← List.prod_toFinset _ (nodup_toList _),toList_toFinset] at hm
  exact hm

theorem index_inj (hv : v ∈ screen u) (hw : w ∈ screen u)
    (e : index u v = index u w) : v=w :=
  funext fun i => radix_unique hv hw univ.toList e i (by simp)

end Grid.Criterion
