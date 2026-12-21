import GridAll
import GridTight

namespace Andreev.Bit

open DG285.Plane Andreev.Lines DG285.Membership.FieldInput Andreev.Unroll Andreev.Network

attribute [local instance] GridInput.fieldFin

abbrev FullInput := {i : GridInput // i.P^2 ≤ Q i.f - i.k}

namespace FullInput

abbrev data (j : FullInput) : GridInput := j.val

variable {p s n m k : ℕ} [hp : Fact p.Prime] (hs : 2 ≤ s)
  (c : RawCircuit n m) (hm : m ≤ s) (f : Polynomial (ZMod p))
  (monic : f.Monic) [irr : Fact (Irreducible f)]

/-- Use the fourth-power order, including the prescribed lower cutoff. -/
noncomputable def fourth (cutoff : ℕ) (card : Q f = gridJohnsonPower p cutoff s ^ 4)
    (low : johnson (Q f) ≤ k) (high : k ≤ Q f / 3) : FullInput := by
  have bounds := gridJohnsonPower_bounds hp.out.one_lt hs cutoff
  have room := grid_johnson_room hs bounds.2.1 bounds.2.2.1 (card ▸ low) (k := k)
    (by rwa [← card])
  have ispow := (isPrimePow_nat_iff (gridJohnsonPower p cutoff s)).mpr
    ⟨p,_,hp.out,gridJohnsonExponent_pos p cutoff s,rfl⟩
  exact ⟨⟨n,m,s,c,hs,hm,p,f,monic,k,gridJohnsonPower p cutoff s,2,ispow,
    le_rfl,card,bounds.2.1,room.1,by rw [card]; exact room.2.1⟩,
    by change gridJohnsonPower p cutoff s ^ 2 ≤ Q f-k; rw [card]; exact room.2.2⟩

/-- Use the least power above the size threshold and exactly ceil(1/θ). -/
noncomputable def fractional {θ : ℝ} (pos : 0 < θ) (up : θ < 1)
    (card : Q f = thetaGridPower p s ^ (2*⌈1/θ⌉₊))
    (window : (Q f : ℝ)^θ ≤ (min (k+1) (Q f-k) : ℕ)) : FullInput := by
  have b := grid_theta_bounds (k := k) hp.out hs pos up
  have room := b.2.2.2.2.2.2 (by rwa [← card])
  exact ⟨⟨n,m,s,c,hs,hm,p,f,monic,k,thetaGridPower p s,⌈1/θ⌉₊,b.1,
    b.2.1,card,b.2.2.1,room.1,by rw [card]; exact room.2.1⟩,
    by change thetaGridPower p s ^ 2 ≤ Q f-k; rw [card]; exact room.2.2⟩

theorem fourth_parameters (cutoff : ℕ) (card : Q f = gridJohnsonPower p cutoff s ^ 4)
    (low : johnson (Q f) ≤ k) (high : k ≤ Q f / 3) :
    let i := (fourth hs c hm f monic cutoff card low high).data
    i.P = gridJohnsonPower p cutoff s ∧ i.r = 2 ∧ i.f.natDegree = f.natDegree ∧
      i.k = k ∧ i.c = c := ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem fractional_parameters {θ : ℝ} (pos : 0 < θ) (up : θ < 1)
    (card : Q f = thetaGridPower p s ^ (2*⌈1/θ⌉₊))
    (window : (Q f : ℝ)^θ ≤ (min (k+1) (Q f-k) : ℕ)) :
    let i := (fractional hs c hm f monic pos up card window).data
    i.P = thetaGridPower p s ∧ i.r = ⌈1/θ⌉₊ ∧ i.f.natDegree = f.natDegree ∧
      i.k = k ∧ i.c = c := ⟨rfl,rfl,rfl,rfl,rfl⟩

set_option maxHeartbeats 800000 in
/-- The same uniform algorithm and both inverse maps cover these two orders. -/
theorem full_cost :
    ∃ w : ∀ j : FullInput, j.data.Table,
      SingleCost (fun j : FullInput => j.data.word) (fun j : FullInput => j.data.number) w ∧
      (∀ j v b, ((w j).symbols v b).card = 1) ∧
      ∀ j : FullInput, ∃ (F : Type) (_ : Field F) (_ : Fintype F)
        (t : Tower F (AdjoinRoot j.data.f)) (u : Scheme F j.data.s)
        (g : KeptGrid t u j.data.k),
        Fintype.card F = j.data.P ∧ g.U = rows t ∧ GridSpec g j.data.padded (w j) :=
  GridInput.allRows data (fun j => j.property)

end FullInput

end Andreev.Bit

#print axioms Andreev.Bit.FullInput.fourth_parameters
#print axioms Andreev.Bit.FullInput.fractional_parameters
#print axioms Andreev.Bit.FullInput.full_cost
