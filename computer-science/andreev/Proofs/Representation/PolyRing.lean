import PolyCost

namespace Andreev.Bit

universe u

theorem PolyCost.add {I : Type u} {A : Type} [Fintype A]
    {x : I → List A} {p : I → ℕ} [∀ t, NeZero (p t)]
    {f g : ∀ t, Polynomial (ZMod (p t))} (hf : PolyCost x f) (hg : PolyCost x g)
    (base : WordTime x (fun t => marks (p t))) :
    PolyCost x (fun t => f t + g t) := by
  intro J B _ y r j source degree
  have modulus := source.trans (base.reindex r)
  refine (((hf _ r j source degree).add (hg _ r j source degree)).mod modulus).congr
    (fun _ => rfl) ?_
  intro s
  rw [Polynomial.coeff_add, ZMod.val_add]

theorem PolyCost.mul {I : Type u} {A : Type} [Fintype A]
    {x : I → List A} {p : I → ℕ} [∀ t, NeZero (p t)]
    {f g : ∀ t, Polynomial (ZMod (p t))} (hf : PolyCost x f) (hg : PolyCost x g)
    (base : WordTime x (fun t => marks (p t))) :
    PolyCost x (fun t => f t * g t) := by
  intro J B _ y r j source degree
  let count (s : J) := j s + 1
  have countTime : WordTime y (fun s => marks (count s)) :=
    degree.add (WordTime.fixed y (marks 1))
  have modulus := source.trans (base.reindex r)
  let K := (s : J) × Fin (count s)
  let input (k : K) := y k.1
  let index (k : K) := marks k.2.val
  let liftIndex (k : K) := r k.1
  let term (s : J) (i : Fin (count s)) :=
    (f (r s)).coeff i.val * (g (r s)).coeff (j s - i.val)
  have readInput := WordTime.fst input index
  have readIndex := WordTime.snd input index
  have readDegree := readInput.trans (degree.reindex (fun k : K => k.1))
  have readSource := readInput.trans (source.reindex (fun k : K => k.1))
  have readModulus := readInput.trans (modulus.reindex (fun k : K => k.1))
  have readLeft := hf _ liftIndex (fun k : K => k.2.val) readSource readIndex
  have readRight := hg _ liftIndex (fun k : K => j k.1 - k.2.val) readSource
    (readDegree.sub readIndex)
  have termTime : WordTime (fun k : K => wordPair (input k) (index k))
      (fun k => marks (term k.1 k.2).val) := by
    refine ((readLeft.mul readRight).mod readModulus).congr (fun _ => rfl) ?_
    intro k
    simp only [term, liftIndex, ZMod.val_mul]
  refine (WordTime.sumMod term modulus countTime termTime).congr (fun _ => rfl) ?_
  intro s
  apply congrArg (fun a : ZMod (p (r s)) => marks a.val)
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b => (f (r s)).coeff a * (g (r s)).coeff b) (j s)]
  exact Fin.sum_univ_eq_sum_range
    (fun i => (f (r s)).coeff i * (g (r s)).coeff (j s - i)) (count s)

#print axioms PolyCost.add
#print axioms PolyCost.mul

end Andreev.Bit
