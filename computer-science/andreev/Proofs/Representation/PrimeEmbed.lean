import ReadPair
import FieldArithmetic
import TableCost
import PrimeOps

namespace Andreev.Bit

open scoped BigOperators

/-- Tabulate the prime-field embedding by summing one for each unit in
the unary rank of the source element. -/
theorem FieldTime.primeEmbed {I : Type*} {A : Type} [Fintype A]
    {p : I → ℕ} [∀ i, Fact (p i).Prime] {K : I → Type} [∀ i, Field (K i)]
    [∀ i, Algebra (ZMod (p i)) (K i)] {x : I → List A} {z : ∀ i, Numbering (K i)}
    (field : FieldTime x z) (hp : WordTime x (fun i => marks (p i))) :
    MapTime x (fun i => Numbering.ofEquiv (primeIndex (p i))) z
      (fun i => algebraMap (ZMod (p i)) (K i)) := by
  refine MapTime.build _ hp field.size ?_
  intro J B _ y s v env arg
  have lengthTime : WordTime y (fun j => marks (v j).val) := arg
  have timedSum := (field.pull s env).sumFin lengthTime
    (fun j _ => (1 : K (s j))) (by
      intro L C _ w t _ context _
      exact ((field.pull s env).pull t context).one)
  refine timedSum.congr (fun _ => rfl) ?_
  intro j
  have cast_eq : algebraMap (ZMod (p (s j))) (K (s j)) (v j) =
      ((v j).val : K (s j)) := by
    calc
      _ = algebraMap (ZMod (p (s j))) (K (s j)) ((v j).val : ZMod (p (s j))) :=
        congrArg _ (ZMod.natCast_zmod_val (v j)).symm
      _ = _ := map_natCast _ _
  change marks ((z (s j)).rank (∑ _ : Fin (v j).val, (1 : K (s j)))).val =
    marks ((z (s j)).rank (algebraMap (ZMod (p (s j))) (K (s j)) (v j))).val
  rw [cast_eq]
  simp

#print axioms FieldTime.primeEmbed

end Andreev.Bit
