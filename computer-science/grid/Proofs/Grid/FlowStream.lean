import Mathlib.Algebra.BigOperators.Fin
import Grid.FlowTree

/-! A stream is consumed left to right. An exact transcript works with
every further suffix. Unexpected choices may fail but cannot create
a positive answer above the specified bit. -/
namespace Grid.Physical
open Finset Succinct SuccinctCost Scan

abbrev ReaderStep (α : Type) := List α → Bool × List α

namespace ReaderStep
variable {α : Type} {x y : Bool} {a c : ℕ} {u v : ReaderStep α}

def Exact (u : ReaderStep α) (x : Bool) (a : ℕ) :=
  (∀ s, (u s).1 = true → x = true) ∧
  ∃ t : List α, t.length = a ∧ ∀ s, u (t ++ s) = (x,s)

def bit (x : Bool) : ReaderStep α := fun s => (x,s)

theorem exact_bit (x : Bool) : Exact (bit (α:=α) x) x 0 :=
  ⟨fun _ h => h,[],rfl,fun _ => rfl⟩

def join (w : Bool) (u v : ReaderStep α) : ReaderStep α := fun s =>
  let a := u s
  let c := v a.2
  (combine w a.1 c.1,c.2)

theorem exact_join (w : Bool) (hu : Exact u x a) (hv : Exact v y c) :
    Exact (join w u v) (combine w x y) (a+c) := by
  obtain ⟨h,t,ht,h₁⟩ := hu
  obtain ⟨g,r,hr,h₂⟩ := hv
  refine ⟨fun s => ?_,t++r,by simp [ht,hr],fun s => ?_⟩
  · cases w
    · simp only [join,combine,if_false,Bool.false_eq_true,Bool.or_eq_true]
      exact Or.imp (h _) (g _)
    · simp only [join,combine,if_true,Bool.and_eq_true]
      exact And.imp (h _) (g _)
  · simp only [List.append_assoc,join,h₁,h₂]

def every : Fold → Bool
  | .all => true
  | .any => false

def loop {m : ℕ} (f : Fold) (p : Fin m → ReaderStep α) :
    (j : ℕ) → j ≤ m → ReaderStep α
  | 0, _ => bit (every f)
  | j+1,h => join (every f) (p ⟨j,h⟩) (loop f p j (Nat.le_of_succ_le h))

def expected {m : ℕ} (f : Fold) (x : Fin m → Bool) (j : ℕ) (h : j ≤ m) :=
  vote f (fun p => below m p j h) x

theorem next {m j : ℕ} (f : Fold) (x : Fin m → Bool) (h : j+1 ≤ m) :
    expected f x (j+1) h =
    combine (every f) (x ⟨j,h⟩) (expected f x j (Nat.le_of_succ_le h)) := by
  cases f <;> simp [expected,vote,existsAt,below,every,combine]

def cnt {m : ℕ} (c : Fin m → ℕ) : (j : ℕ) → j ≤ m → ℕ
  | 0, _ => 0
  | j+1,h => c ⟨j,h⟩ + cnt c j (Nat.le_of_succ_le h)

theorem exact_loop {m : ℕ} (f : Fold) (p : Fin m → ReaderStep α)
    (x : Fin m → Bool) (c : Fin m → ℕ) (hp : ∀ i, Exact (p i) (x i) (c i))
    (j : ℕ) (h : j ≤ m) : Exact (loop f p j h) (expected f x j h) (cnt c j h) := by
  induction j with
  | zero => cases f <;> exact exact_bit _
  | succ j ih => rw [loop,next,cnt]; exact exact_join _ (hp _) (ih _)

theorem total {m : ℕ} (c : Fin m → ℕ) : cnt c m le_rfl = ∑ t, c t := by
  have H (j : ℕ) (h : j ≤ m) : cnt c j h = ∑ t : Fin j, c (t.castLE h) := by
    induction j with
    | zero => simp [cnt]
    | succ j ih =>
      rw [cnt,ih,Fin.sum_univ_castSucc,add_comm]
      rfl
  exact H m le_rfl

end ReaderStep
end Grid.Physical
