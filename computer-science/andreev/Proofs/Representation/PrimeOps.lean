import WordArrayBuild
import TransitionCode
import MembershipField

namespace Andreev.Bit

/-- Natural residue representatives for the prime field. -/
def primeIndex (p : ℕ) [NeZero p] : Fin p ≃ ZMod p where
  toFun i := (i.val : ZMod p)
  invFun a := ⟨a.val,a.val_lt⟩
  left_inv i := Fin.ext ((ZMod.val_natCast _).trans (Nat.mod_eq_of_lt i.isLt))
  right_inv := ZMod.natCast_zmod_val

theorem primeIndex_zero (p : ℕ) [NeZero p] : ((primeIndex p).symm 0).val = 0 :=
  ZMod.val_zero

variable {I : Type*} {A : Type} [Fintype A]
  {x : I → List A} {p : I → ℕ} [∀ t, NeZero (p t)]

/-- Compute addition and multiplication arrays directly from the
unary modulus. The same proof also covers composite positive moduli. -/
theorem WordTime.residueOps (base : WordTime x (fun t => marks (p t))) :
    WordTime x (fun t => wordPair
      (numericTable (opValues (primeIndex (p t)) (· + ·)))
      (numericTable (opValues (primeIndex (p t)) (· * ·)))) := by
  let J := (t : I) × Fin (p t * p t)
  let env (j : J) := x j.1
  let pos (j : J) := marks j.2.val
  let args (j : J) := finProdFinEquiv.symm j.2
  have baseJ := (WordTime.fst env pos).trans (base.reindex Sigma.fst)
  have idx := WordTime.snd env pos
  have left : WordTime (fun j => wordPair (env j) (pos j))
      (fun j => marks (args j).1.val) := idx.div baseJ
  have right : WordTime (fun j => wordPair (env j) (pos j))
      (fun j => marks (args j).2.val) := idx.mod baseJ
  have val (t : I) (i : Fin (p t)) : (primeIndex (p t) i).val = i.val :=
    (ZMod.val_natCast _).trans (Nat.mod_eq_of_lt i.isLt)
  refine (WordTime.arrayBuild _ (base.mul base) base ?_).pair
    (WordTime.arrayBuild _ (base.mul base) base ?_)
  · refine ((left.add right).mod baseJ).congr (fun _ => rfl) ?_
    intro j
    change _ = marks (primeIndex (p j.1) (args j).1 + primeIndex (p j.1) (args j).2).val
    rw [ZMod.val_add, val, val]
  · refine ((left.mul right).mod baseJ).congr (fun _ => rfl) ?_
    intro j
    change _ = marks (primeIndex (p j.1) (args j).1 * primeIndex (p j.1) (args j).2).val
    rw [ZMod.val_mul, val, val]

#print axioms primeIndex
#print axioms primeIndex_zero
#print axioms WordTime.residueOps

end Andreev.Bit
