import ResidueTime
import UniformReadout
import WordArrayBuild

namespace Andreev.Bit

open Polynomial DG285.Membership.FieldInput

universe u

variable {I : Type u} {A : Type} [Fintype A]
  {x : I → List A} {p : I → ℕ} [∀ t, Fact (p t).Prime]
  {f : ∀ t, Polynomial (ZMod (p t))}

/-- Build the two arithmetic arrays in canonical coefficient order.
The modulus may be any monic polynomial. -/
theorem WordTime.extensionOps (hm : ∀ t, (f t).Monic) (hf : PolyCost x f)
    (base : WordTime x (fun t => marks (p t)))
    (degree : WordTime x (fun t => marks (f t).natDegree))
    (order : WordTime x (fun t => marks (Q (f t)))) :
    WordTime x (fun t => wordPair
      (numericTable (opValues (index (f t) (hm t)) (· + ·)))
      (numericTable (opValues (index (f t) (hm t)) (· * ·)))) := by
  let J := (t : I) × Fin (Q (f t) * Q (f t))
  let r (j : J) := j.1
  let env (j : J) := x (r j)
  let pos (j : J) := marks j.2.val
  let input (j : J) := wordPair (env j) (pos j)
  let d (j : J) := (f (r j)).natDegree
  let bound (j : J) := d j + d j + 1
  letI : ∀ j : J, Fact (p (r j)).Prime := fun j => inferInstanceAs (Fact (p j.1).Prime)
  letI : ∀ j : J, NeZero (p (r j)) := fun j => ⟨(Fact.out : (p (r j)).Prime).ne_zero⟩
  let args (j : J) := finProdFinEquiv.symm j.2
  let a (j : J) := polyRep (d j) (args j).1
  let b (j : J) := polyRep (d j) (args j).2
  have data := WordTime.fst env pos
  have offset := WordTime.snd env pos
  have baseJ := data.trans (base.reindex r)
  have degreeJ : WordTime input (fun j => marks (d j)) :=
    data.trans (degree.reindex r)
  have orderJ := data.trans (order.reindex r)
  have left : WordTime input (fun j => marks (args j).1.val) := offset.div orderJ
  have right : WordTime input (fun j => marks (args j).2.val) := offset.mod orderJ
  have repA : PolyCost input a := PolyCost.rep (fun j => (args j).1) baseJ degreeJ orderJ left
  have repB : PolyCost input b := PolyCost.rep (fun j => (args j).2) baseJ degreeJ orderJ right
  have boundJ : WordTime input (fun j => marks (bound j)) :=
    (degreeJ.add degreeJ).add (WordTime.fixed input (marks 1))
  have space : WordTime input (fun j => marks (p (r j) ^ bound j)) := by
    refine ((orderJ.mul orderJ).mul baseJ).congr (fun _ => rfl) ?_
    intro j
    simp only [bound, d, Q, pow_add, pow_one]
  have degA (j : J) : (a j).natDegree ≤ d j := polyRep_degree _ _
  have degB (j : J) : (b j).natDegree ≤ d j := polyRep_degree _ _
  have degAdd (j : J) : (a j + b j).natDegree < bound j :=
    Nat.lt_succ_of_le ((natDegree_add_le _ _).trans
      ((max_le (degA j) (degB j)).trans (Nat.le_add_right _ _)))
  have degMul (j : J) : (a j * b j).natDegree < bound j :=
    Nat.lt_succ_of_le (natDegree_mul_le.trans (Nat.add_le_add (degA j) (degB j)))
  have fJ := hf.reindex r data
  have entryAdd := PolyCost.residue fJ (repA.add repB baseJ) degAdd
    baseJ degreeJ orderJ boundJ space (fun j => hm (r j))
  have entryMul := PolyCost.residue fJ (repA.mul repB baseJ) degMul
    baseJ degreeJ orderJ boundJ space (fun j => hm (r j))
  refine (WordTime.arrayBuild _ (order.mul order) order ?_).pair
    (WordTime.arrayBuild _ (order.mul order) order ?_)
  · refine entryAdd.congr (fun _ => rfl) ?_
    intro j
    rw [residueIndex_eq _ (hm (r j)), map_add]
    simp only [opValues, index_eq_mk, a, b, d, args, r, polyRep]
  · refine entryMul.congr (fun _ => rfl) ?_
    intro j
    rw [residueIndex_eq _ (hm (r j)), map_mul]
    simp only [opValues, index_eq_mk, a, b, d, args, r, polyRep]

#print axioms WordTime.extensionOps

end Andreev.Bit
