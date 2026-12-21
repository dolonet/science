import ReadInput
import CopyStream

namespace Andreev.Bit

open Andreev.Projection

variable {K : Type} [Field K] {q k : ℕ}

def bitTape (e : Fin q ≃ K) (f : BoundedPolynomial K k) : List Bool :=
  List.ofFn fun i : Fin ((k+1)*q) => Function.uncurry (unaryBits e f) (finProdFinEquiv.symm i)

theorem bitTape_length (e : Fin q ≃ K) (f : BoundedPolynomial K k) :
    (bitTape e f).length = (k+1)*q := List.length_ofFn _

theorem bitTape_injective (e : Fin q ≃ K) : Function.Injective (bitTape (k := k) e) := by
  intro f g h
  have he := List.ofFn_injective h
  apply (unary_injective e)
  funext i j
  simpa only [Equiv.symm_apply_apply, Function.uncurry_apply_pair] using
    congrFun he (finProdFinEquiv (i,j))

def request : Piece q k → Request
  | .inl a => .inl a
  | .inr pair => .inr (finProdFinEquiv pair).val

theorem request_in_range (e : Fin q ≃ K) (f : BoundedPolynomial K k) (t : List (Piece q k)) :
    inRange (bitTape e f) (t.map request) := by
  intro j hj
  obtain ⟨a,_,he⟩ := List.mem_map.mp hj
  cases a with
  | inl a => cases he
  | inr pair =>
    rw [bitTape_length, ← Sum.inr.inj he]
    exact (finProdFinEquiv pair).isLt

private theorem get_bit {d : ℕ} (a : Fin d → Bool) (i : Fin d) :
    (List.ofFn a).get? i.val = some (a i) := by simp [List.ofFnNthVal, i.isLt]

theorem fetch_pieces (e : Fin q ≃ K) (f : BoundedPolynomial K k) (t : List (Piece q k)) :
    (t.map request).map (fetchToken (bitTape e f)) = t.map (fill e f) := by
  rw [List.map_map]
  apply congrArg (fun u => t.map u)
  funext a
  rcases a with c | ⟨i,j⟩
  · rfl
  · simp only [Function.comp_apply, request, fill, fetchToken, bitTape, get_bit,
      Equiv.symm_apply_apply, Function.uncurry_apply_pair, Option.some.injEq]

#print axioms bitTape_length
#print axioms bitTape_injective
#print axioms request_in_range
#print axioms fetch_pieces

end Andreev.Bit
