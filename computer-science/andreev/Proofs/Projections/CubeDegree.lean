import WitnessCost
import Mathlib.Data.Nat.Choose.Central

namespace Andreev.Modular

variable {I K : Type} [DecidableEq I] [Field K]

noncomputable def bit (i : I) (x : Finset I) : K := if i ∈ x then 1 else 0

/-- Degree on the Boolean cube, with variables identified with membership tests. -/
inductive Deg (I K : Type) [DecidableEq I] [Field K] : ℕ → (Finset I → K) → Prop where
  | const (a : K) : Deg I K 0 (fun _ => a)
  | var (i : I) : Deg I K 1 (bit i)
  | add {d} {f g} : Deg I K d f → Deg I K d g → Deg I K d (fun x => f x + g x)
  | mul {d e} {f g} : Deg I K d f → Deg I K e g → Deg I K (d+e) (fun x => f x * g x)
  | le {d e} {f} : Deg I K d f → d ≤ e → Deg I K e f

noncomputable def piece (s : Finset I) (x : Finset I) : K := if s ⊆ x then 1 else 0

noncomputable def series [Fintype I] (c : Finset I → K) (x : Finset I) :=
  ∑ s, c s * piece s x

def Represents [Fintype I] (d : ℕ) (f : Finset I → K) :=
  ∃ c : Finset I → K, (∀ s, d < s.card → c s = 0) ∧ series c = f

theorem piece_mul (s t x : Finset I) :
    piece (K := K) s x * piece t x = piece (s ∪ t) x := by
  by_cases a : s ⊆ x <;> by_cases b : t ⊆ x <;> simp [piece,Finset.union_subset_iff,a,b]

#print axioms piece_mul

end Andreev.Modular
