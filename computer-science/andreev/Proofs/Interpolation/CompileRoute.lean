import PathMatching

namespace Andreev.Bit

variable {d : ℕ} (p : ForwardMatch (portWidth d))

noncomputable def ForwardMatch.network : PortNetwork where
  ret
    | 0, v => (p.atPath 0 v).leafCode
    | h+1, v => (p.atPath (h+1) v).returnCode
  send h v b a := (p.atPath (h+1) v).sendCode b a
  up _ _ _ _ := false
  down _ _ _ _ := false

theorem ForwardMatch.routePath {h : ℕ} (le : h ≤ d) (v : ℕ) (S : Fin (portWidth h) → Bool)
    (j : Fin (portWidth h)) :
    p.network.route h v S j = (p.atPath h v).answer S j := by
  induction h generalizing v with
  | zero => exact (p.atPath 0 v).routeLeaf S j
  | succ h ih =>
    rw [PortNetwork.route]
    have eq (b : Bool) (a : Fin (portWidth h)) :
        xor (p.network.route h (portPath v b) (p.network.toChild h v S b) a)
          (p.network.up h v b a) =
        ((p.atPath (h+1) v).child b (portWidth h)).answer
          (fun r => sendBit (portWidth_succ h) S r ((p.atPath (h+1) v).sendCode b r)) a := by
      rw [ih (Nat.le_of_succ_le le), p.atBranch le]
      simp [network]
      refine congrArg (fun u => ((p.atPath (h+1) v).child b (portWidth h)).answer u a) ?_
      funext r
      simp [PortNetwork.toChild,network]
    simp only [eq]
    exact (p.atPath (h+1) v).routeLayer (portWidth_succ h) S j

theorem ForwardMatch.routeAll (S : Fin (portWidth d) → Bool) (j : Fin (portWidth d)) :
    p.network.route d 0 S j = p.answer S j := by
  rw [p.routePath (le_refl d), p.atRoot]

#print axioms ForwardMatch.network
#print axioms ForwardMatch.routePath
#print axioms ForwardMatch.routeAll

end Andreev.Bit
