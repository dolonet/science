import TruthLoops

namespace Andreev.Bit

universe u

variable {I : Type u} {A : Type} [Fintype A] {x : I → List A}

theorem MapTime.isInjective {V W : I → Type} {e : ∀ i, Numbering (V i)}
    {f : ∀ i, Numbering (W i)} {a : ∀ i, V i → W i}
    (time : MapTime x e f a) (src : SizeTime x e) (tgt : SizeTime x f) :
    WordTime x (fun i => [truthBit (Function.Injective (a i))]) := by
  refine WordTime.forallIndex (fun i v => ∀ w, a i v = a i w → v = w) src ?_
  intro J B _ y s v env hv
  refine WordTime.forallIndex (fun j w => a (s j) (v j) = a (s j) w → v j = w)
    (src.pull s env) ?_
  intro K C _ z t w env' hw
  have original := env'.trans (WordTime.reindex env t)
  have map := time.pull (s ∘ t) original
  have size := tgt.pull (s ∘ t) original
  have left := hv.pull t env'
  exact ((map.apply size left).eq (map.apply size hw)).implies (left.eq hw)

#print axioms Andreev.Bit.MapTime.isInjective

end Andreev.Bit
