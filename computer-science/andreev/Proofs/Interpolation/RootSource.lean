import CollapsePort

namespace Andreev.Bit

variable {s d : ℕ}

def rootSource (x : Fin s → Bool) (g : ℕ → Bool → Bool → Bool)
    (R : Fin (portWidth d) → Bool) (j : Fin (portWidth d)) : Bool :=
  if h : j.val / 4 < s then
    if j.val % 4 = 0 then x ⟨j.val/4,h⟩ else false
  else if j.val % 4 < 2 then R j
  else if hh : j.val % 4 = 2 then
    g (j.val / 4) (R ⟨4*(j.val/4),by omega⟩) (R ⟨4*(j.val/4)+1,by omega⟩)
  else false

def RootEq (x : Fin s → Bool) (g : ℕ → Bool → Bool → Bool)
    (P : PortNetwork) (S : Fin (portWidth d) → Bool) : Prop :=
  ∀ j, S j = rootSource x g (P.route d 0 S) j

def rootOutput {k : ℕ} (h : k < 2^d) : Fin (portWidth d) :=
  ⟨4*k + 2, by unfold portWidth; omega⟩

#print axioms rootSource
#print axioms RootEq
#print axioms rootOutput

end Andreev.Bit
