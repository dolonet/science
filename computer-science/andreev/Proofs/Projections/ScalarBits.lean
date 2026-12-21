import TraceControlsField
import SymbolNumber
import TableCost

namespace Andreev.Bit

open DG29.TraceControls

def scalarBit : Bool ≃ Bit where
  toFun b := if b then 1 else 0
  invFun x := decide (x = 1)
  left_inv b := by cases b <;> decide
  right_inv := by decide

theorem scalarBit_xor (a b : Bool) : scalarBit (xor a b) = scalarBit a + scalarBit b := by
  cases a <;> cases b <;> decide

theorem bit_xor (a b : Bit) :
    scalarBit.symm (a+b) = xor (scalarBit.symm a) (scalarBit.symm b) := by
  apply scalarBit.injective
  simp only [Equiv.apply_symm_apply,scalarBit_xor]

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {V : I → Type} {e : ∀ i, Numbering (V i)} {a : ∀ i, V i → Bool}
  {b : ∀ i, V i → Bit}

theorem TestTime.scalar (h : TestTime x e (fun i j => a i j = true)) (size : SizeTime x e)
    (num : Numbering Bit) :
    MapTime x e (fun _ => num) (fun i j => scalarBit (a i j)) := by
  have count : SizeTime x (fun _ => num) := WordTime.fixed x _
  refine MapTime.build _ size count ?_
  intro J B _ y r v env arg
  have digit := ((h.toMap size).pull r env).apply (WordTime.fixed y (marks 2)) arg
  exact (digit.toSymbol.trans (WordTime.symbol _ (fun t => [scalarBit t]))).toValue num

theorem MapTime.digits {num : Numbering Bit}
    (h : MapTime x e (fun _ => num) b) (size : SizeTime x e) :
    TestTime x e (fun i j => scalarBit.symm (b i j) = true) := by
  refine TestTime.build _ size ?_
  intro J B _ y r v env arg
  have val := (h.pull r env).apply (WordTime.fixed y _) arg
  have eq (b : Bool) : truthBit (b = true) = b := Bool.eq_iff_iff.mpr (truthBit_iff _)
  simpa only [eq] using
    val.toSymbol.trans (WordTime.symbol _ (fun t => [scalarBit.symm t]))

#print axioms scalarBit_xor
#print axioms bit_xor
#print axioms TestTime.scalar
#print axioms MapTime.digits

end Andreev.Bit
