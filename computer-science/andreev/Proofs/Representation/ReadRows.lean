import ReadHorner
import ReadInput
import ReadableTable

namespace Andreev.Bit

open Andreev.Projection Andreev.Network

variable {K : Type} [Field K] [DecidableEq K] {q k n : ℕ}
    {P : (Fin n → Bool) → Prop} (e : Fin q ≃ K) (w : ReadableTable K k P)

/-- Each symbol in the one list reads true. Only marked symbols are promised. -/
def label (i : Fin n) (x : K) := decide (x ∈ w.symbols i true)

theorem label_correct (f : {f : BoundedPolynomial K k // ∀ x, w.matrix x (f.val.eval x) = true})
    (i : Fin n) : label w i (f.val.val.eval (w.address i)) = (w.equiv f).val i := by
  have hr := w.reads f i
  cases h : (w.equiv f).val i
  · rw [h] at hr
    exact decide_eq_false (fun h' => Finset.disjoint_left.mp (w.disjoint i) hr h')
  · rw [h] at hr
    exact decide_eq_true hr

def script (indices : List (Fin n)) : List (Piece q k) :=
  indices.bind fun i => rowPieces e (w.address i) (label w i) k

def instructions (f : BoundedPolynomial K k) (indices : List (Fin n)) : List Op :=
  indices.bind fun i => rowOps e (w.address i) (label w i) f

theorem fill_script (f : BoundedPolynomial K k) (indices : List (Fin n)) :
    (script e w indices).map (fill e f) = code (instructions e w f indices) := by
  induction indices with
  | nil => rfl
  | cons i l ih =>
    unfold script instructions at *
    rw [List.cons_bind, List.cons_bind, code_append, List.map_append, ih, fill_row]

theorem script_length (indices : List (Fin n)) (hk : k < q) :
    (script e w indices).length ≤ indices.length * (12 * (q+1)^4) := by
  let f : BoundedPolynomial K k := ⟨0, by simp⟩
  rw [← List.length_map (f := fill e f), fill_script]
  induction indices with
  | nil => simp [instructions, code]
  | cons i l ih =>
    unfold instructions at *
    rw [List.cons_bind, code_append, List.length_append, List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact Nat.add_le_add ih (row_length _ _ _ _ hk)

theorem instructions_run (f : {f : BoundedPolynomial K k // ∀ x, w.matrix x (f.val.eval x) = true})
    (indices : List (Fin n)) :
    Runs (instructions e w f.val indices) 0 (indices.map (w.equiv f).val) := by
  induction indices with
  | nil => exact Runs.nil
  | cons i l ih =>
    rw [List.map_cons, ← label_correct w f i]
    exact row_runs e (w.address i) (label w i) f.val ih

#print axioms label_correct
#print axioms fill_script
#print axioms script_length
#print axioms instructions_run

end Andreev.Bit
