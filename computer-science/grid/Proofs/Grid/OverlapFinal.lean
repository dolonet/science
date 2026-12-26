import Grid.LossWindowBounds
import Grid.OverlapNine

/-! The finite bounds in Theorem 9 and the refinement in Appendix D.2,
specialized to the lattice and the actual counts of distinct searches. -/
namespace Grid.OverlapBound

theorem bounds {G : Type} [LinearOrderedAddCommGroup G] (X : Finset G) (o : Anchor G) (hn : 1 < X.card) :
    let b := boundary X
    let r := X.card - b
    let q := 1 - ((good X).card:ℚ)/(searches X).card
    0 < r ∧
    ((4/3:ℚ)*(2/3:ℚ)^b-(1/3:ℚ)^X.card)/(1+4*(2/3:ℚ)^b) ≤ q ∧
    q ≤ ((b:ℚ)^2+5*b+16)*(2/3:ℚ)^b ∧
    q ≤ 9 * (b:ℚ)*X.card/r*(2/3:ℚ)^b := by
  intro b r q
  have add : ∀ x y v : G, x < y → x+v < y+v :=
    fun _ _ _ h => add_lt_add_right h _
  obtain ⟨hb,hl⟩ := boundary_pos_lt o hn
  have hr : 0 < r := Nat.sub_pos_of_lt hl
  have he : b+r = X.card := Nat.add_sub_of_le hl.le
  obtain ⟨lower,upper⟩ := lossWindow_probability X o inferInstance add hn
  refine ⟨hr,lower,upper,nine hb hr he q (sub_le_self _ (by positivity)) ?_⟩
  apply (lossWindow_union_bound X o inferInstance add hn).trans
  exact add_le_add_right (weighted X hb hr he (attained hn).1) _

theorem finite_bounds {d : ℕ} (X : Finset (Fin d → ℤ)) (hn : 1 < X.card) :
    let b := boundary X
    let r := X.card - b
    let q := 1 - ((good X).card:ℚ)/(searches X).card
    0 < r ∧
    ((4/3:ℚ)*(2/3:ℚ)^b-(1/3:ℚ)^X.card)/(1+4*(2/3:ℚ)^b) ≤ q ∧
    q ≤ ((b:ℚ)^2+5*b+16)*(2/3:ℚ)^b ∧
    q ≤ 9 * (b:ℚ)*X.card/r*(2/3:ℚ)^b := by
  letI := Isolation.lexOrder d
  exact bounds X (axes (Fin d)) hn

end Grid.OverlapBound
