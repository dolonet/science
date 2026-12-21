import RouteLayer
import LeafSelect

namespace Andreev.Bit

def portWidth (h : ℕ) := 4 * 2^h

theorem portWidth_succ (h : ℕ) : portWidth (h+1) = 2 * portWidth h := by
  simp only [portWidth, pow_succ]
  ring

def portPath (v : ℕ) (b : Bool) := 2*v + b.toNat

/-- At height h each path has 4 times 2^h positions. The send codes and
both inversion flags are indexed by the child height and the parent path. -/
structure PortNetwork where
  ret : ∀ h : ℕ, ℕ → Fin (portWidth h) → Fin 4
  send : ∀ h : ℕ, ℕ → Bool → Fin (portWidth h) → Fin 4
  up : ∀ h : ℕ, ℕ → Bool → Fin (portWidth h) → Bool
  down : ∀ h : ℕ, ℕ → Bool → Fin (portWidth h) → Bool

def PortNetwork.toChild (P : PortNetwork) (h v : ℕ) (S : Fin (portWidth (h+1)) → Bool)
    (b : Bool) (a : Fin (portWidth h)) : Bool :=
  xor (sendBit (portWidth_succ h) S a (P.send h v b a)) (P.down h v b a)

def PortNetwork.route (P : PortNetwork) :
    ∀ h : ℕ, ℕ → (Fin (portWidth h) → Bool) → Fin (portWidth h) → Bool
  | 0, v, S, j => leafBit S j (P.ret 0 v j)
  | h+1, v, S, j =>
    returnBit (portWidth_succ h) S
      (fun b a => xor (P.route h (portPath v b) (P.toChild h v S b) a) (P.up h v b a))
      j (P.ret (h+1) v j)

#print axioms portWidth_succ
#print axioms PortNetwork.toChild
#print axioms PortNetwork.route

end Andreev.Bit
