import SwapLayer

namespace Andreev.Bit

private theorem leafCode_le (p : ForwardMatch 4) (j : Fin 4) :
    (p.leafCode j).val ≤ j.val := by
  unfold ForwardMatch.leafCode
  split
  · rename_i edge
    have before := p.forward 0 j ((truthBit_iff _).mp edge)
    change 0 < j.val at before
    omega
  · split
    · rename_i edge
      have before := p.forward 1 j ((truthBit_iff _).mp edge)
      change 1 < j.val at before
      omega
    · split
      · rename_i edge
        have before := p.forward 2 j ((truthBit_iff _).mp edge)
        change 2 < j.val at before
        omega
      · exact Nat.zero_le _

def packSwapLeaf (j : Fin (portWidth 0)) (c : Fin 4) (b : Fin (swapLeafWidth j)) :=
  codeDigit c (decide (b.val = 1))

theorem swapLeaf_roundtrip :
    ∀ (j : Fin (portWidth 0)) (c : Fin 4), c.val ≤ j.val →
      readCode (swapLeafDigit (packSwapLeaf j c) false)
        (swapLeafDigit (packSwapLeaf j c) true) = c := by decide

noncomputable def ForwardMatch.compileSwaps {d : ℕ} (p : ForwardMatch (portWidth d)) :
    SwapNetwork where
  lambda h v a := (p.atPath (h+1) v).swapLambda (portWidth_succ h) a
  rho h v a := (p.atPath (h+1) v).swapRho (portWidth_succ h) a
  tau h v a := (p.atPath (h+1) v).swapTau (portWidth_succ h) a
  leaf v j := packSwapLeaf j ((p.atPath 0 v).leafCode j)
  up _ _ _ _ := false
  down _ _ _ _ := false

theorem ForwardMatch.compileSwaps_leaf {d : ℕ} (p : ForwardMatch (portWidth d))
    (v : ℕ) (j : Fin (portWidth 0)) :
    p.compileSwaps.toPort.ret 0 v j = (p.atPath 0 v).leafCode j :=
  swapLeaf_roundtrip _ _ (leafCode_le (p.atPath 0 v) j)

theorem ForwardMatch.compileSwaps_send {d : ℕ} (p : ForwardMatch (portWidth d))
    (h v : ℕ) (S : Fin (portWidth (h+1)) → Bool) (b : Bool) (a : Fin (portWidth h)) :
    p.compileSwaps.toPort.toChild h v S b a =
      S (swapSource (portWidth_succ h) a
        (xor b ((p.atPath (h+1) v).swapLambda (portWidth_succ h) a))) := by
  have eq := p.compileSwaps.send_equation h v S b a
  change xor _ false = _ at eq
  simpa only [Bool.xor_false] using eq

/-- All returns, including those ignored by the parent, evaluate as specified
by the matching at that path. Its sources may be arbitrary. -/
theorem ForwardMatch.swap_routePath {d h : ℕ} (p : ForwardMatch (portWidth d))
    (le : h ≤ d) (v : ℕ) (S : Fin (portWidth h) → Bool) (j : Fin (portWidth h)) :
    p.compileSwaps.toPort.route h v S j = (p.atPath h v).answer S j := by
  induction h generalizing v with
  | zero =>
    rw [PortNetwork.route, p.compileSwaps_leaf]
    exact (p.atPath 0 v).routeLeaf S j
  | succ h ih =>
    let q := p.atPath (h+1) v
    let P := p.compileSwaps
    have child (b : Bool) (i : Fin (portWidth h)) :
        P.toPort.route h (portPath v b) (P.toPort.toChild h v S b) i =
        (q.child b (portWidth h)).answer
          (fun k => S (swapSource (portWidth_succ h) k
            (xor b (q.swapLambda (portWidth_succ h) k)))) i := by
      rw [ih (Nat.le_of_succ_le le), p.atBranch le]
      exact congrArg (fun F => (q.child b (portWidth h)).answer F i)
        (funext fun k => p.compileSwaps_send h v S b k)
    have even (a : Fin (portWidth h)) :
        P.toPort.route (h+1) v S (halfLeft (portWidth_succ h) a) =
          q.answer S (halfLeft (portWidth_succ h) a) := by
      rw [PortNetwork.route]
      change returnBit (portWidth_succ h) S (fun b i => xor (P.toPort.route h (portPath v b)
        (P.toPort.toChild h v S b) i) (P.up h v b i)) _ _ = _
      rw [P.return_left, child]
      change xor _ false = _
      simpa only [Bool.xor_false] using q.swap_even_answer (portWidth_succ h) S a
    have odd (a : Fin (portWidth h)) :
        P.toPort.route (h+1) v S (halfRight (portWidth_succ h) a) =
          q.answer S (halfRight (portWidth_succ h) a) := by
      rw [PortNetwork.route]
      change returnBit (portWidth_succ h) S (fun b i => xor (P.toPort.route h (portPath v b)
        (P.toPort.toChild h v S b) i) (P.up h v b i)) _ _ = _
      rw [P.return_right]
      simp only [child]
      change (if q.swapTau (portWidth_succ h) a then _ else xor _ false) = _
      simpa only [Bool.xor_false] using q.swap_odd_answer (portWidth_succ h) S a
    have eq := swapSource_halfIndex (portWidth_succ h) j
    rw [← eq]
    cases swapParity j
    · exact even (halfIndex (portWidth_succ h) j)
    · exact odd (halfIndex (portWidth_succ h) j)

theorem ForwardMatch.swap_routeAll {d : ℕ} (p : ForwardMatch (portWidth d))
    (S : Fin (portWidth d) → Bool) (j : Fin (portWidth d)) :
    p.compileSwaps.toPort.route d 0 S j = p.answer S j := by
  rw [p.swap_routePath le_rfl, p.atRoot]

theorem ForwardMatch.swap_route_eq_network {d h : ℕ} (p : ForwardMatch (portWidth d))
    (le : h ≤ d) (v : ℕ) (S : Fin (portWidth h) → Bool) (j : Fin (portWidth h)) :
    p.compileSwaps.toPort.route h v S j = p.network.route h v S j := by
  rw [p.swap_routePath le, p.routePath le]

#print axioms swapLeaf_roundtrip
#print axioms ForwardMatch.compileSwaps
#print axioms ForwardMatch.compileSwaps_leaf
#print axioms ForwardMatch.compileSwaps_send
#print axioms ForwardMatch.swap_routeAll
#print axioms ForwardMatch.swap_route_eq_network

end Andreev.Bit
