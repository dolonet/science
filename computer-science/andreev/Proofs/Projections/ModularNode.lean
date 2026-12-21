import LinearRepeat
import CubeOperations

namespace Andreev.Modular

open scoped Classical

variable {p n : ℕ} [Fact p.Prime]

def flag (p : ℕ) (b : Bool) : ZMod p := if b then 1 else 0

def polar (b : Bool) (z : ZMod p) := if b then z else 1-z

inductive Op (p : ℕ) where
  | someBit (target result : Bool)
  | residue (a : ZMod p)

noncomputable def Op.eval (g : Op p) (x : Fin n → Bool) : Bool :=
  match g with
  | .someBit target result => if ∃ i, x i = target then result else !result
  | .residue a => decide ((∑ i, flag p (x i)) = a)

def factor (p t : ℕ) := t*(p-1)

def Fits {I : Type} [DecidableEq I] [Fintype I] (t : ℕ) (g : Op p)
    (b : Fin n → Finset I → Bool) : Prop :=
  ∃ (E : Finset (Finset I)) (F : (Fin n → ZMod p) → ZMod p),
    p^t * E.card ≤ 2^Fintype.card I ∧
    (∀ x, x ∉ E → F (fun i => flag p (b i x)) = flag p (g.eval (fun i => b i x))) ∧
    ∀ (d : ℕ) (v : Fin n → Finset I → ZMod p), (∀ i, Deg I (ZMod p) d (v i)) →
      Deg I (ZMod p) (factor p t * d) (fun x => F (fun i => v i x))

theorem polar_flag (t b : Bool) :
    polar t (flag p b) = flag p (decide (b = t)) := by
  cases t <;> cases b <;> simp [polar, flag]

theorem polar_degree {I : Type} [DecidableEq I] {d : ℕ} {v : Finset I → ZMod p}
    (b : Bool) (h : Deg I (ZMod p) d v) :
    Deg I (ZMod p) d (fun x => polar b (v x)) := by
  cases b
  · exact (Deg.fixed 1).sub h
  · exact h

#print axioms polar_flag
#print axioms polar_degree

end Andreev.Modular
