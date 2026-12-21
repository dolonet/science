import OrbitTables
import Mathlib.FieldTheory.Finite.GaloisField

namespace Andreev.CubicFiber

variable {K E T I : Type*} [Field K] [Field E] [Fintype K] [Fintype E] [Fintype I]

/-- Extend the representatives along a field embedding, preserving the row assignments. -/
noncomputable def SideData.map {x : T → K} (side : SideData (I := I) x)
    (ι : K →+* E) : SideData (I := I) (ι ∘ x) := by
  have map_tau (a z : K) : ι (tau a z) = tau (ι a) (ι z) := by
    simp [tau]
  refine
    { a := ι side.a
      a_ne_zero := ?_
      x := ι ∘ side.x
      x_ne_zero := ?_
      x_ne_pole := ?_
      moved := ?_
      distinct_orbits := ?_
      i := side.i
      row_orbit := ?_
      c := side.c
      d := side.d
      degree_eq := side.degree_eq
      c_pos := side.c_pos
      degree_le := side.degree_le
      degree_small := ?_ }
  · intro h
    exact side.a_ne_zero (ι.injective (h.trans (map_zero ι).symm))
  · intro j h
    exact side.x_ne_zero j (ι.injective (h.trans (map_zero ι).symm))
  · intro j h
    exact side.x_ne_pole j (ι.injective h)
  · intro j h
    exact side.moved j (ι.injective ((map_tau _ _).trans h))
  · intro j l h
    apply side.distinct_orbits j l
    simpa only [Function.comp_apply, ← map_tau, ι.injective.eq_iff] using h
  · intro j
    simpa only [Function.comp_apply, ← map_tau, ι.injective.eq_iff] using side.row_orbit j
  · have hcard : Fintype.card K ≤ Fintype.card E :=
      Fintype.card_le_of_injective ι ι.injective
    exact side.degree_small.trans (Real.sqrt_le_sqrt (by exact_mod_cast hcard))

#print axioms SideData.map

end Andreev.CubicFiber

namespace Andreev.Comparison

open Andreev.Digits Andreev.CubicFiber

variable {T I J : Type*} [Fintype T] [Fintype I] [Fintype J]

/-- The comparison table over a prime field from side data over that same field. -/
theorem prime_comparison_table {p : ℕ} [Fact p.Prime] {x : T → ZMod p}
    (e : T) (left : SideData (I := I) x) (right : SideData (I := J) x)
    (hp : 5 ≤ p) (b : ZMod 3) (hb : b ≠ 0) (k D : ℕ) (hk : k ≤ p / 3)
    (hD : 0 < D) (hd : D ≤ k)
    (hn : 6 * (Fintype.card T - 1) ≤ D)
    (hsmall : (200 : ℝ) * (D : ℝ) ≤ Real.sqrt p) :
    Tested x k (LinearMap.range (pull left.i) ⊔ LinearMap.range (pull right.i)) e b := by
  have hprime := Fact.out (p := p.Prime)
  have h₂ : (2 : ZMod p) ≠ 0 := by
    intro hz
    have hz' : ((2 : ℕ) : ZMod p) = 0 := hz
    have hh := (CharP.cast_eq_zero_iff (ZMod p) p 2).mp hz'
    have hle := Nat.le_of_dvd (by decide : 0 < 2) hh
    omega
  have h₃ : p % 3 ≠ 0 := by
    intro hz
    have hdiv : 3 ∣ p := Nat.dvd_of_mod_eq_zero hz
    have heq := (Nat.dvd_prime_two_le hprime (by decide : 2 ≤ 3)).mp hdiv
    omega
  have hcard : Fintype.card (ZMod p) = p := ZMod.card p
  have hk' : k ≤ Fintype.card (ZMod p) / 3 := by simpa only [hcard] using hk
  have hs' : (200 : ℝ) * (D : ℝ) ≤ Real.sqrt (Fintype.card (ZMod p)) := by
    simpa only [hcard] using hsmall
  by_cases hsplit : p % 3 = 1
  · exact split_comparison_table e left right (by simpa only [hcard] using hsplit)
      h₂ b hb k D hk' hD hd hn hs'
  · let ι : ZMod p →+* GaloisField p 2 := algebraMap (ZMod p) (GaloisField p 2)
    have hE : Fintype.card (GaloisField p 2) = Fintype.card (ZMod p) ^ 2 := by
      rw [hcard]
      exact GaloisField.card p 2 (by decide : (2 : ℕ) ≠ 0)
    have hq : Fintype.card (ZMod p) % 3 = 2 := by rw [hcard]; omega
    exact nonsplit_comparison_table ι e (left.map ι) (right.map ι)
      hE hq h₂ b hb k D hk' hD hd hn hs'

#print axioms prime_comparison_table

end Andreev.Comparison
