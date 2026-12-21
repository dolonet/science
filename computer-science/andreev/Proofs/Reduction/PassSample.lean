import UniformSample
import TraceBijection
import ReadableTable

namespace Andreev.Network

open Polynomial Andreev.PowerTest Andreev.Projection Andreev.Digits

variable {K E : Type} [Field K] [Field E] [Fintype K]

/-- Every passing trace passes on some dense set. This condition is
independent of the comparison addresses and the character used to read them. -/
def TestRows (ι : K →+* E) (D : ℕ) (U : Finset K) : Prop :=
  ∀ W : K[X], W.natDegree ≤ D → ∀ (g : Eˣ) (e : K) (Z : K[X]),
    Pass ι W e g U D Z →
      ∃ R : Finset K, 2 * Fintype.card K ≤ 3 * R.card ∧ Pass ι W e g R D Z

theorem TestRows.mono {ι : K →+* E} {D : ℕ} {S U : Finset K}
    (h : TestRows ι D S) (sub : S ⊆ U) : TestRows ι D U := by
  rintro W hw g e Z ⟨hz,he,hr⟩
  exact h W hw g e Z ⟨hz, he, fun x hx => hr x (sub hx)⟩

/-- Count both polynomials and the anchor unit. One choice of rows suffices
even before the factors and the program are known. -/
theorem pass_sample [Fintype E] (ι : K →+* E) (D : ℕ)
    (size : Fintype.card E ≤ Fintype.card K ^ 2) :
    ∃ S : Finset K, S.card ≤ sampleSize (2*D+3) (Fintype.card K) ∧ TestRows ι D S := by
  classical
  letI : Fintype (BoundedPolynomial K D) := boundedPolynomialFintype D
  let I := BoundedPolynomial K D × BoundedPolynomial K D × Eˣ
  have count : Fintype.card (BoundedPolynomial K D) = Fintype.card K ^ (D+1) :=
    (Fintype.card_congr (boundedPolynomialEquiv D)).trans (by simp)
  have card : Fintype.card I ≤ Fintype.card K ^ (2*D+3+1) := by
    have hu : Fintype.card Eˣ ≤ Fintype.card K ^ 2 :=
      (Fintype.card_le_of_injective (fun a : Eˣ => (a : E)) Units.ext).trans size
    dsimp only [I]
    rw [Fintype.card_prod, Fintype.card_prod, count,
      show 2*D+3+1 = (D+1)+(D+1+2) by omega, pow_add _ (D+1) (D+1+2), pow_add _ (D+1) 2]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hu)
  let good (i : I) (x : K) := ∃ u : Eˣ, SameAction (Fintype.card K) i.2.2 u ∧
    ι (i.2.1.val.eval x) = ι (i.1.val.eval x) * ((u : E) + ↑(u⁻¹ : Eˣ))
  obtain ⟨S,hs,hit⟩ := uniform_sample good _ card
  refine ⟨S,hs,?_⟩
  rintro W hw g e Z ⟨hz,he,hr⟩
  obtain ⟨R,dense,ok⟩ := hit (⟨W,hw⟩,⟨Z,hz⟩,g) hr
  exact ⟨R,dense,hz,he,ok⟩

#print axioms TestRows
#print axioms TestRows.mono
#print axioms pass_sample

end Andreev.Network
