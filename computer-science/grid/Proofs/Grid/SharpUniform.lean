import Grid.SharpUniformStarts
import Grid.LossWindow

/-! The two transverse remainders for the actual counts have constant four. -/
namespace Grid.Longitudinal
open Finset Estimates
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℤ}

private noncomputable def axisOrder (ι : Type) [Fintype ι] : LinearOrder ι :=
  LinearOrder.lift' (Fintype.equivFin ι) (Fintype.equivFin ι).injective

private noncomputable def cellOrder (ι : Type) [Fintype ι] : LinearOrder (ι → ℤ) := by
  letI : LinearOrder ι := axisOrder ι
  letI : IsWellFounded ι (· < ·) := ⟨Finite.wellFounded_of_trans_of_irrefl (· < ·)⟩
  letI : IsWellOrder ι (· < ·) := {}
  exact (inferInstance : LinearOrder (Lex (ι → ℤ)))

private theorem cellOrder_add (ι : Type) [Fintype ι] :
    ∀ x y v : ι → ℤ, (cellOrder ι).lt x y → (cellOrder ι).lt (x+v) (y+v) := by
  intro x y v h
  letI : LinearOrder ι := axisOrder ι
  change Pi.Lex (· < ·) (fun {_} => (· < ·)) x y at h
  change Pi.Lex (· < ·) (fun {_} => (· < ·)) (x+v) (y+v)
  obtain ⟨j,hj,hxy⟩ := h
  exact ⟨j,fun k hk => congrArg (· + v k) (hj k hk),add_lt_add_right hxy (v j)⟩

theorem sharp_search_card (i : ι) :
    0 ≤ (spreadSearches n i).card / (3:ℚ)^volume n ∧
      (spreadSearches n i).card / (3:ℚ)^volume n < 4*beta^(n i).toNat := by
  apply sharp_search_card_of_tail
  exact lossWindow_tail (screen n) (axes ι) (cellOrder ι) (cellOrder_add ι)
    (transverseStarts n i) (transverseStarts_subset n i) (n i).toNat
    (fun _ ht => transverseStarts_loss ht)

/-- All five actual-count formulas, their row case, and the two strict
bounds for the concrete transverse cardinalities. -/
theorem theorem12_actual (hn : ∀ j, 1 ≤ n j) (i : ι) (hN : 2 ≤ (n i).toNat) :
    let N := (n i).toNat
    let Ep := (shortPatches n i).card / (2:ℚ)^volume n
    let Es := (spreadSearches n i).card / (3:ℚ)^volume n
    Uniform N (area n i) (counts n) Ep Es ∧
      (0 ≤ Ep ∧ Ep < 4*beta^N) ∧ (0 ≤ Es ∧ Es < 4*beta^N) :=
  ⟨concrete_errors hn i hN, sharp_patch_card hN, sharp_search_card i⟩

end Grid.Longitudinal
