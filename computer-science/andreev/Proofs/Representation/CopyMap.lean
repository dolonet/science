import CompareGraph

/-! A connected region of copies for each source vertex. Extra edges within
a region may be kept. The comparison edges may have either orientation. -/

namespace Andreev.Network

variable {V E I B T : Type}

/-- Connectivity of a fiber is expressed by propagation of any predicate
that is invariant across all the copy edges. -/
structure CopyMap (H : Graph V E I) (u v : T → B) where
  place : E ↪ T
  owner : B → V
  covers : Function.Surjective owner
  ends : ∀ e, (owner (u (place e)) = H.src e ∧ owner (v (place e)) = H.dst e) ∨
    (owner (u (place e)) = H.dst e ∧ owner (v (place e)) = H.src e)
  same : ∀ t, t ∉ Set.range place → owner (u t) = owner (v t)
  propagate : ∀ P : B → Prop, (∀ t, t ∉ Set.range place → (P (u t) ↔ P (v t))) →
    ∀ x y, owner x = owner y → P x → P y

variable {H : Graph V E I} {u v : T → B}

def CopyMap.test (M : CopyMap H u v) (t : T) (b : Bool) : Prop :=
  (∀ e, M.place e = t → H.tests e b) ∧ (t ∉ Set.range M.place → b = false)

def CopyMap.Passes (M : CopyMap H u v) (a b : ZMod 3) (f : B → ZMod 3) : Prop :=
  f (u (M.place H.anchor)) = a ∧ f (v (M.place H.anchor)) = b ∧
  ∀ t, M.test t (decide (f (v t) ≠ f (u t)))

end Andreev.Network
