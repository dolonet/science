import PortNetwork

namespace Andreev.Bit

private theorem liftChild (P : PortNetwork) (h v : ℕ) (b : Bool)
    (j : Fin (portWidth (h+1))) (a : Fin (portWidth h))
    (earlier : a < halfIndex (portWidth_succ h) j) (c : Bool) :
    (∃ d : Bool, ∀ S, xor (P.toChild h v S b a) c = d) ∨
      ∃ i : Fin (portWidth (h+1)), i < j ∧
        ∃ d : Bool, ∀ S, xor (P.toChild h v S b a) c = xor (S i) d := by
  have beforePair : a.val < j.val / 2 := earlier
  by_cases left : P.send h v b a = 1
  · have hi : halfLeft (portWidth_succ h) a < j := by
      change 2 * a.val < j.val
      omega
    refine Or.inr ⟨_, hi, xor (P.down h v b a) c, ?_⟩
    intro S
    simp [PortNetwork.toChild, sendBit, left, Bool.xor_assoc]
  by_cases right : P.send h v b a = 2
  · have hi : halfRight (portWidth_succ h) a < j := by
      change 2 * a.val + 1 < j.val
      omega
    refine Or.inr ⟨_, hi, xor (P.down h v b a) c, ?_⟩
    intro S
    simp [PortNetwork.toChild, sendBit, left, right, Bool.xor_assoc]
  · refine Or.inl ⟨xor (xor false (P.down h v b a)) c, ?_⟩
    intro S
    simp [PortNetwork.toChild, sendBit, left, right]

/-- With all selector codes and inversions fixed, each return is constant
or a possibly complemented copy of one strictly earlier source. -/
theorem PortNetwork.collapse (P : PortNetwork) (h v : ℕ) (j : Fin (portWidth h)) :
    (∃ c : Bool, ∀ S, P.route h v S j = c) ∨
      ∃ i : Fin (portWidth h), i < j ∧ ∃ c : Bool, ∀ S, P.route h v S j = xor (S i) c := by
  induction h generalizing v with
  | zero =>
    simp only [PortNetwork.route, leafBit]
    by_cases valid : 1 ≤ (P.ret 0 v j).val ∧ (P.ret 0 v j).val ≤ j.val
    · have earlier : (⟨(P.ret 0 v j).val - 1, by omega⟩ : Fin (portWidth 0)) < j := by
        change (P.ret 0 v j).val - 1 < j.val
        omega
      exact Or.inr ⟨_, earlier, false, fun S => by simp [valid]⟩
    · exact Or.inl ⟨false, fun S => by rw [if_neg valid]⟩
  | succ h ih =>
    simp only [PortNetwork.route, returnBit]
    by_cases localCopy : P.ret (h+1) v j = 1 ∧ j.val % 2 = 1
    · have earlier : halfLeft (portWidth_succ h) (halfIndex (portWidth_succ h) j) < j := by
        change 2 * (j.val / 2) < j.val
        omega
      exact Or.inr ⟨_, earlier, false, fun S => by simp [localCopy]⟩
    simp only [if_neg localCopy]
    let a := halfIndex (portWidth_succ h) j
    have child (b : Bool) :
        (∃ c : Bool, ∀ S, xor (P.route h (portPath v b) (P.toChild h v S b) a)
          (P.up h v b a) = c) ∨
        ∃ i : Fin (portWidth (h+1)), i < j ∧ ∃ c : Bool, ∀ S,
          xor (P.route h (portPath v b) (P.toChild h v S b) a) (P.up h v b a) = xor (S i) c := by
      rcases ih (portPath v b) a with ⟨c, hc⟩ | ⟨i, hi, c, hc⟩
      · exact Or.inl ⟨xor c (P.up h v b a), fun S => by rw [hc]⟩
      · simpa only [hc, Bool.xor_assoc] using
          liftChild P h v b j i hi (xor c (P.up h v b a))
    by_cases firstChild : P.ret (h+1) v j = 2
    · simpa only [if_pos firstChild] using child false
    simp only [if_neg firstChild]
    by_cases secondChild : P.ret (h+1) v j = 3
    · simpa only [if_pos secondChild] using child true
    · exact Or.inl ⟨false, fun S => by simp [secondChild]⟩

/-- Agreement on the strict source prefix suffices for agreement on this return. -/
theorem PortNetwork.route_eq_of_prefix (P : PortNetwork) (h v : ℕ) (j : Fin (portWidth h))
    (S T : Fin (portWidth h) → Bool) (agree : ∀ i, i < j → S i = T i) :
    P.route h v S j = P.route h v T j := by
  rcases P.collapse h v j with ⟨c, hc⟩ | ⟨i, hi, c, hc⟩
  · rw [hc, hc]
  · rw [hc, hc, agree i hi]

#print axioms PortNetwork.collapse
#print axioms PortNetwork.route_eq_of_prefix

end Andreev.Bit
