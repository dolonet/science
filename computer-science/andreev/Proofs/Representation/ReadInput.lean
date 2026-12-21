import ReadSteps
import ReadLength

namespace Andreev.Bit

open Andreev.Projection

/-- A fixed token or a copy of one unary coefficient bit. -/
abbrev Piece (q k : ℕ) := Token ⊕ (Fin (k+1) × Fin q)

variable {K : Type} [Field K] {q k : ℕ}

def unaryBits (e : Fin q ≃ K) (f : BoundedPolynomial K k) (i : Fin (k+1)) (j : Fin q) :=
  decide (j.val < (e.symm (f.val.coeff i.val)).val)

def fill (e : Fin q ≃ K) (f : BoundedPolynomial K k) : Piece q k → Token
  | .inl a => a
  | .inr (i,j) => if unaryBits e f i j then .inc else .nop

theorem unary_injective (e : Fin q ≃ K) : Function.Injective (unaryBits (k := k) e) := by
  intro f g h
  apply (boundedPolynomialEquiv k).injective
  funext i
  apply e.symm.injective
  apply Fin.ext
  change (e.symm (f.val.coeff i.val)).val = (e.symm (g.val.coeff i.val)).val
  have ha := congrFun (congrFun h i) (e.symm (f.val.coeff i.val))
  have hb := congrFun (congrFun h i) (e.symm (g.val.coeff i.val))
  simp [unaryBits] at ha hb
  omega

private theorem pieces_digits (q : ℕ) (a : Fin q) :
    (List.finRange (q*q)).map (fun i => decide (i.val < q * a.val)) = digits q a.val := by
  have h := Nat.mul_le_mul_left q a.isLt.le
  apply List.ext_get
  · simp only [List.length_map, List.length_finRange, digits, List.length_append,
      List.length_replicate]
    omega
  intro i hi hj
  rw [List.get_map, List.get_finRange]
  unfold digits
  by_cases hl : i < q * a.val
  · rw [List.get_append_left _ _ (by simpa using hl), List.get_replicate]
    exact decide_eq_true hl
  · have hlt : i - (List.replicate (q*a.val) true).length <
        (List.replicate (q*q-q*a.val) false).length := by
      simp only [digits, List.length_append, List.length_replicate] at hj ⊢
      omega
    rw [@List.get_append_right Bool i _ _ (by simpa using hl) hj hlt, List.get_replicate]
    exact decide_eq_false hl

def copies (q : ℕ) (i : Fin (k+1)) : List (Piece q k) :=
  (List.finRange (q*q)).map (fun j => .inr (i,(finProdFinEquiv.symm j).1))

private theorem add_tokens (bs : List Bool) :
    code (bs.map Op.add) = bs.map (fun b => if b then Token.inc else Token.nop) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    change (if b then Token.inc else Token.nop) :: code (bs.map Op.add) = _
    rw [ih, List.map_cons]

theorem fill_copies (e : Fin q ≃ K) (f : BoundedPolynomial K k) (i : Fin (k+1)) :
    (copies q i).map (fill e f) =
      code ((digits q (e.symm (f.val.coeff i.val)).val).map Op.add) := by
  rw [copies, List.map_map, add_tokens, ← pieces_digits, List.map_map]
  apply congrArg (fun u => (List.finRange (q*q)).map u)
  funext j
  simp only [Function.comp_apply, fill, unaryBits]
  have hq : 0 < q := (e.symm 0).isLt |> Nat.zero_lt_of_lt
  have ha : (finProdFinEquiv.symm j : Fin q × Fin q).1.val = j.val / q := rfl
  simp only [decide_eq_true_eq, ha, Nat.div_lt_iff_lt_mul hq, Nat.mul_comm q]

def stepPieces (e : Fin q ≃ K) (x : K) (i : Fin (k+1)) : List (Piece q k) :=
  copies q i ++ (encodeOp (.table (transitions e x))).map Sum.inl

def rowPieces (e : Fin q ≃ K) (x : K) (y : K → Bool) (k : ℕ) : List (Piece q k) :=
  (code (List.replicate (e.symm 0).val (.add true))).map Sum.inl ++
  (List.finRange (k + 1)).reverse.bind (stepPieces e x) ++
  (code [.table (List.ofFn (fun i => (y (e i)).toNat)), .emit]).map Sum.inl

private theorem fill_constants (e : Fin q ≃ K) (f : BoundedPolynomial K k) (t : List Token) :
    (t.map Sum.inl).map (fill e f) = t := by
  simp [List.map_map, Function.comp_def, fill]

theorem fill_row (e : Fin q ≃ K) (f : BoundedPolynomial K k) (x : K) (y : K → Bool) :
    (rowPieces e x y k).map (fill e f) = code (rowOps e x y f) := by
  rw [rowPieces, rowOps, List.map_append, List.map_append, code_append, code_append,
      fill_constants, fill_constants]
  congr 2
  generalize (List.finRange (k + 1)).reverse = l
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.cons_bind, List.cons_bind, code_append, List.map_append, ih,
        stepPieces, List.map_append, fill_constants, fill_copies, stepOps, code_append]
    simp [code]

#print axioms unary_injective
#print axioms fill_copies
#print axioms fill_row

end Andreev.Bit
