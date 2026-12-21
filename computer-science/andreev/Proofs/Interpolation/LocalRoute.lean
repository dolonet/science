import NetworkLane

namespace Andreev.Bit

theorem portPath_valid {d h v : ℕ} (above : h < d) (valid : v < 2^(d-(h+1)))
    (b : Bool) : portPath v b < 2^(d-h) := by
  have split : d-h = (d-(h+1))+1 := by omega
  rw [split, pow_succ]
  cases b
  · change 2*v + 0 < 2^(d-(h+1))*2
    omega
  · change 2*v + 1 < 2^(d-(h+1))*2
    omega

/-- Only selectors on paths within the depth bound affect a return. -/
theorem PortNetwork.route_local {d : ℕ} {P Q : PortNetwork}
    (ret : ∀ h, h ≤ d → ∀ v, v < 2^(d-h) → ∀ j, P.ret h v j = Q.ret h v j)
    (send : ∀ h, h < d → ∀ v, v < 2^(d-(h+1)) → ∀ b j, P.send h v b j = Q.send h v b j)
    (up : P.up = Q.up) (down : P.down = Q.down) :
    ∀ h, h ≤ d → ∀ v, v < 2^(d-h) → ∀ S j, P.route h v S j = Q.route h v S j := by
  intro h
  induction h with
  | zero =>
    intro le v valid S j
    simp only [PortNetwork.route, ret 0 le v valid j]
  | succ h ih =>
    intro le v valid S j
    have above : h < d := le
    have child (b : Bool) : P.toChild h v S b = Q.toChild h v S b := by
      funext a
      simp only [PortNetwork.toChild, send h above v valid b a, down]
    simp only [PortNetwork.route, ret (h+1) le v valid j, up, child,
      ih (Nat.le_of_lt above) _ (portPath_valid above valid _)]

private theorem rootSource_local {s d : ℕ} (x : Fin s → Bool)
    {g f : ℕ → Bool → Bool → Bool} (op : ∀ r, r < 2^d → g r = f r)
    (R : Fin (portWidth d) → Bool) (j : Fin (portWidth d)) :
    rootSource x g R j = rootSource x f R j := by
  have block : j.val / 4 < 2^d := by
    have pos := j.isLt
    unfold portWidth at pos
    omega
  simp only [rootSource, op _ block]

theorem RootProgram.local_iff {s d : ℕ} {u w : RootProgram s} (big : 2*s < 2^d)
    (x : Fin s → Bool)
    (ret : ∀ h, h ≤ d → ∀ v, v < 2^(d-h) → ∀ j, u.graph.ret h v j = w.graph.ret h v j)
    (send : ∀ h, h < d → ∀ v, v < 2^(d-(h+1)) → ∀ b j, u.graph.send h v b j = w.graph.send h v b j)
    (up : u.graph.up = w.graph.up) (down : u.graph.down = w.graph.down)
    (op : ∀ r, r < 2^d → u.op r = w.op r)
    (flip : u.flip = w.flip) (pad : u.pad = w.pad) :
    u.accepts big x ↔ w.accepts big x := by
  have read : u.read x = w.read x := by
    funext a
    simp only [RootProgram.read, flip]
  simp only [RootProgram.accepts, read, pad]
  have equiv (S : Fin (portWidth d) → Bool) :
      RootEq (w.read x) u.op u.graph S ↔ RootEq (w.read x) w.op w.graph S := by
    have route : u.graph.route d 0 S = w.graph.route d 0 S :=
      funext (u.graph.route_local ret send up down d le_rfl 0 (by simp) S)
    simp only [RootEq, route, rootSource_local (w.read x) op]
  simp only [equiv]

#print axioms portPath_valid
#print axioms PortNetwork.route_local
#print axioms RootProgram.local_iff

end Andreev.Bit
