import TraceListing
import ScalarBits
import SymbolNumber

namespace Andreev.Bit

open DG29.TraceControls

def switchWord {V : Type} (e : Numbering V) (b : V → Bit) : List Bool :=
  List.ofFn (fun j => scalarBit.symm (b (e.elem j)))

theorem switchWord_injective {V : Type} (e : Numbering V) :
    Function.Injective (switchWord e) := by
  intro b c h
  funext v
  obtain ⟨j, rfl⟩ := e.elem.surjective v
  apply scalarBit.symm.injective
  unfold switchWord at h
  exact congrFun (List.ofFn_injective h) j

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {W : I → Type} {w : ∀ i, Numbering (W i)} {p : ∀ i, W i → Bit}

theorem switchWord_time_iff (num : Numbering Bit) (size : SizeTime x w) :
    WordTime x (fun i => switchWord (w i) (p i)) ↔ MapTime x w (fun _ => num) p := by
  constructor
  · intro h
    have test := TestTime.ofBools (e := w) (a := fun i j => scalarBit.symm (p i j)) h
    simpa only [Equiv.apply_symm_apply] using test.scalar size num
  · intro h
    exact TestTime.toBools (h.digits size)

end Andreev.Bit

#print axioms Andreev.Bit.switchWord_injective
#print axioms Andreev.Bit.switchWord_time_iff
