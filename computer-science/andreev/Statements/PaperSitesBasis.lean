import RawClock
import MatrixTime
import CompareDigits
import CandidateCode

namespace Andreev.Bit.PaperSites

open DG29.TraceControls

section Basis

variable {F : Type} [Field F] [Algebra Bit F] {m : ℕ}

/-- The basis vectors specified by the chosen coordinates. -/
noncomputable def basisVector (a : F ≃ₗ[Bit] (Fin m → Bit)) (j : Fin m) :=
  a.symm (Pi.basisFun Bit (Fin m) j)

/-- Evaluate the vector indexed by a binary word using just the basis elements. -/
noncomputable def basisSum (v : Fin m → F) (n : ℕ) : F :=
  ∑ j : Fin m, scalarBit (n.testBit j.val) • v j

theorem basisSum_coord (a : F ≃ₗ[Bit] (Fin m → Bit)) (n : ℕ) (j : Fin m) :
    a (basisSum (basisVector a) n) j = scalarBit (n.testBit j.val) := by
  classical
  simp only [basisSum, basisVector, map_sum, map_smul, LinearEquiv.apply_symm_apply,
    Finset.sum_apply, Pi.smul_apply, Pi.basisFun_apply, Pi.single_apply, smul_eq_mul]
  rw [Finset.sum_eq_single j]
  · simp
  · intro l _ hl
    have ne : j ≠ l := Ne.symm hl
    simp [hl, ne]
  · simp

end Basis

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {F : I → Type} [∀ i, Field (F i)] [∀ i, Fintype (F i)] [∀ i, Algebra Bit (F i)]
  {f : ∀ i, Numbering (F i)} {m : I → ℕ}
  {a : ∀ i, F i ≃ₗ[Bit] (Fin (m i) → Bit)}

/-- Invert the table of sums of subsets of the supplied basis.
There are exactly as many subsets as field elements. -/
theorem basisCoordinates (field : FieldTime x f)
    (card : ∀ i, Fintype.card (F i) = 2 ^ m i)
    (ms : WordTime x (fun i => marks (m i))) (num : Numbering Bit)
    (vec : MapTime x (fun i => Numbering.fin (m i)) f (fun i => basisVector (a i))) :
    MatrixTime x f (fun i => Numbering.fin (m i)) (fun _ => num)
      (fun i v j => a i v j) := by
  classical
  have width : SizeTime x (fun i => Numbering.fin (2 ^ m i)) := by
    refine field.size.congr (fun _ => rfl) ?_
    intro i
    exact congrArg marks ((f i).size_card.trans (card i))
  have injective (i : I) : Function.Injective
      (fun v : Fin (2 ^ m i) => basisSum (basisVector (a i)) v.val) := by
    intro v w same
    apply Fin.ext
    apply Andreev.Direct.bits_injective v.isLt w.isLt
    intro j hj
    apply scalarBit.injective
    simpa only [basisSum_coord] using congrArg (fun z => a i z ⟨j, hj⟩) same
  let words (i : I) : Fin (2 ^ m i) ≃ F i :=
    Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨injective i, by rw [Fintype.card_fin, card i]⟩)
  have forward : MapTime x (fun i => Numbering.fin (2 ^ m i)) f (fun i => words i) := by
    refine MapTime.build _ width field.size ?_
    intro J B _ y s v env arg
    have ops := field.pull s env
    have dims := env.trans (ms.reindex s)
    change ValueTime y (fun t => f (s t))
      (fun t => basisSum (basisVector (a (s t))) (v t).val)
    unfold basisSum
    refine ops.sumFin dims (fun t j => scalarBit ((v t).val.testBit j.val) •
      basisVector (a (s t)) j) ?_
    intro K C _ z u j sub idx
    have orig := sub.trans (env.reindex u)
    have fld := ops.pull u sub
    have vector := (vec.pull (s ∘ u) orig).apply fld.size idx
    have bit := (width.pull (s ∘ u) orig).bitDigit (arg.pull u sub) idx (fun t => (j t).isLt)
    refine (ValueTime.cond bit vector fld.zero).congr (fun _ => rfl) ?_
    intro t
    apply congrArg (fun z => marks ((f (s (u t))).rank z).val)
    cases h : (v (u t)).val.testBit (j t).val <;>
      simp [Numbering.rank, Numbering.fin, h, show scalarBit false = 0 from rfl, show scalarBit true = 1 from rfl]
  have inverse := forward.inverse words width field.size
  have bits : SizeTime x (fun _ => num) := WordTime.fixed x _
  refine MatrixTime.build _ field.size ms bits ?_
  intro J B _ y s v j env hv hj
  have pulled := width.pull s env
  have rank := (inverse.pull s env).apply pulled hv
  have digit := pulled.bitDigit rank hj (fun t => (j t).isLt)
  have bit := (digit.trans (WordTime.symbol _ (fun b => [scalarBit b]))).toValue num
  refine bit.congr (fun _ => rfl) ?_
  intro t
  apply congrArg (fun z => marks (num.rank z).val)
  have read : basisSum (basisVector (a (s t))) ((words (s t)).symm (v t)).val = v t :=
    (words (s t)).apply_symm_apply (v t)
  exact (basisSum_coord (a (s t)) _ (j t)).symm.trans
    (congrArg (fun z => a (s t) z (j t)) read)

#print axioms basisCoordinates

end Andreev.Bit.PaperSites
