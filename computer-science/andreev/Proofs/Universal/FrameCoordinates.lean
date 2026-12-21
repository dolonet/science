import RawClock
import FrameCriterion
import MatrixTime

namespace Andreev.Bit

open DG29.TraceControls

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}

/-- Read the power-basis coordinates of every numbered field element. -/
theorem FieldTime.frameBits {F : I → Type} [∀ i, Field (F i)]
    [∀ i, Fintype (F i)] [∀ i, Algebra Bit (F i)]
    {f : ∀ i, Numbering (F i)} {m : I → ℕ} (field : FieldTime x f)
    (card : ∀ i, Fintype.card (F i) = 2 ^ m i)
    (ms : WordTime x (fun i => marks (m i))) (e : ∀ i, BitFrame (F i) (m i))
    (alpha : ValueTime x f (fun i => (e i).alpha)) (num : Numbering Bit) :
    MatrixTime x f (fun i => Numbering.fin (m i)) (fun _ => num)
      (fun i v j => (e i).coord v j) := by
  classical
  have width : SizeTime x (fun i => Numbering.fin (2 ^ m i)) := by
    refine field.size.congr (fun _ => rfl) ?_
    intro i
    have size : (f i).size = Fintype.card (F i) := by
      simpa only [Fintype.card_fin] using Fintype.card_congr (f i).elem
    exact congrArg marks (size.trans (card i))
  let words (i : I) : Fin (2 ^ m i) ≃ F i :=
    Equiv.ofBijective (fun v => Andreev.Bit.rawWord (e i).alpha (m i) v.val)
      ((e i).fullWords.bijective (card i))
  have forward : MapTime x (fun i => Numbering.fin (2 ^ m i)) f (fun i => words i) := by
    refine MapTime.build _ width field.size ?_
    intro J B _ y s v env arg
    exact (field.pull s env).rawWord (alpha.pull s env)
      (env.trans (ms.reindex s)) (width.pull s env) arg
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
  have read : Andreev.Bit.rawWord (e (s t)).alpha (m (s t)) ((words (s t)).symm (v t)).val = v t :=
    (words (s t)).apply_symm_apply (v t)
  exact ((e (s t)).raw_coord _ (j t)).symm.trans
    (congrArg (fun z => (e (s t)).coord z (j t)) read)

#print axioms Andreev.Bit.FieldTime.frameBits

end Andreev.Bit
