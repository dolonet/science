import NandNetwork

namespace Andreev.Network

structure Graph (V E I : Type) where
  src : E → V
  dst : E → V
  anchor : E
  tests : E → Bool → Prop
  data : I ↪ E
  loopless : ∀ e, src e ≠ dst e
  connected : ∀ v, Relation.ReflTransGen (DG285.Sign.Adjacent src dst) (src anchor) v
  away : ∀ i, data i ≠ anchor
  free : ∀ i b, tests (data i) b

variable {V E I : Type}

def Graph.hit (H : Graph V E I) (f : V → ZMod 3) (e : E) : Bool :=
  decide (f (H.dst e) ≠ f (H.src e))

def Graph.Passes (H : Graph V E I) (f : V → ZMod 3) : Prop :=
  f (H.src H.anchor) = 0 ∧ f (H.dst H.anchor) = 1 ∧ ∀ e, H.tests e (H.hit f e)

end Andreev.Network
