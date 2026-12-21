import SwapOrientation

namespace Andreev.Bit

variable {n m : ℕ}

private theorem parity_eq_of_oriented {b₁ b₂ r : Bool}
    (eq : xor b₁ r = xor b₂ r) : b₁ = b₂ := by
  cases b₁ <;> cases b₂ <;> cases r <;> simp_all

/-- A crossing request is carried through the chosen child. If no request
ends here, a forced read from its unoccupied child return supplies zero. -/
theorem ForwardMatch.swap_child_answer (p : ForwardMatch n) (h : n = 2*m)
    (S : Fin n → Bool) (j : Fin n)
    (nonlocal : ∀ i, p.link i j → i.val/2 ≠ j.val/2) :
    let a := halfIndex h j
    let b := xor (swapParity j) (p.swapRho h a)
    (p.child b m).answer
      (fun i => S (swapSource h i (xor b (p.swapLambda h i)))) a = p.answer S j := by
  let a := halfIndex h j
  let b := xor (swapParity j) (p.swapRho h a)
  change (p.child b m).answer (fun i => S (swapSource h i (xor b (p.swapLambda h i)))) a =
    p.answer S j
  by_cases matched : ∃ i, p.link i j
  · obtain ⟨i, edge⟩ := matched
    have req : p.request (p.color (i,j)) i j := ⟨⟨edge, nonlocal i edge⟩, rfl⟩
    have color : b = p.color (i,j) := p.swapRho_spec h req
    have request : p.request b i j := color.symm ▸ req
    have childLink : (p.child b m).link (halfIndex h i) a :=
      (p.child_link b).mpr ⟨i, j, request, rfl, rfl⟩
    rw [(p.child b m).answer_of_link _ childLink, p.answer_of_link S edge,
      p.swapLambda_spec h request, swapSource_halfIndex]
  · have childNone : ¬ ∃ i, (p.child b m).link i a := by
      rintro ⟨k, edge⟩
      obtain ⟨i, target, req, _, targetPair⟩ := (p.child_link b).mp edge
      have pair : halfIndex h target = a := Fin.ext targetPair
      have side : swapParity target = swapParity j := by
        apply parity_eq_of_oriented (r := p.swapRho h a)
        have eq := p.swapRho_spec h req
        rwa [pair] at eq
      have same : target = j := by
        calc
          target = swapSource h (halfIndex h target) (swapParity target) :=
            (swapSource_halfIndex h target).symm
          _ = swapSource h (halfIndex h j) (swapParity j) := by
            rw [side, pair]
          _ = j := swapSource_halfIndex h j
      exact matched ⟨i, same ▸ req.1.1⟩
    rw [(p.child b m).answer_of_unmatched _ childNone, p.answer_of_unmatched S matched]

theorem ForwardMatch.swap_even_answer (p : ForwardMatch n) (h : n = 2*m)
    (S : Fin n → Bool) (a : Fin m) :
    let b := p.swapRho h a
    (p.child b m).answer (fun i => S (swapSource h i (xor b (p.swapLambda h i)))) a =
      p.answer S (halfLeft h a) := by
  have side : swapParity (halfLeft h a) = false := swapParity_source h a false
  have pair : halfIndex h (halfLeft h a) = a := halfIndex_swapSource h a false
  have nonlocal (i : Fin n) (edge : p.link i (halfLeft h a)) :
      i.val/2 ≠ (halfLeft h a).val/2 := by
    have before : i.val < (halfLeft h a).val := p.forward _ _ edge
    change i.val < 2*a.val at before
    change i.val/2 ≠ (2*a.val)/2
    omega
  simpa only [side, pair, Bool.false_xor] using p.swap_child_answer h S (halfLeft h a) nonlocal

theorem ForwardMatch.swap_odd_answer (p : ForwardMatch n) (h : n = 2*m)
    (S : Fin n → Bool) (a : Fin m) :
    (if p.swapTau h a then S (halfLeft h a)
    else let b := !p.swapRho h a
      (p.child b m).answer (fun i => S (swapSource h i (xor b (p.swapLambda h i)))) a) =
      p.answer S (halfRight h a) := by
  by_cases shortWire : p.link (halfLeft h a) (halfRight h a)
  · rw [if_pos ((p.swapTau_spec h a).mpr shortWire), p.answer_of_link S shortWire]
  · have tau : p.swapTau h a = false := by
      apply Bool.eq_false_iff.mpr
      exact fun yes => shortWire ((p.swapTau_spec h a).mp yes)
    rw [if_neg (by simp [tau])]
    have side : swapParity (halfRight h a) = true := swapParity_source h a true
    have pair : halfIndex h (halfRight h a) = a := halfIndex_swapSource h a true
    have nonlocal (i : Fin n) (edge : p.link i (halfRight h a)) :
        i.val/2 ≠ (halfRight h a).val/2 := by
      intro samePair
      have before : i.val < (halfRight h a).val := p.forward _ _ edge
      change i.val < 2*a.val+1 at before
      change i.val/2 = (2*a.val+1)/2 at samePair
      have left : i = halfLeft h a := Fin.ext (by
        change i.val = 2*a.val
        omega)
      exact shortWire (left ▸ edge)
    simpa only [side, pair, Bool.true_xor] using p.swap_child_answer h S (halfRight h a) nonlocal

#print axioms ForwardMatch.swap_child_answer
#print axioms ForwardMatch.swap_even_answer
#print axioms ForwardMatch.swap_odd_answer

end Andreev.Bit
