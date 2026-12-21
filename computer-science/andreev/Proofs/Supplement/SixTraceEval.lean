import SixRaw
import SixPolynomial
import SixAbsolute

namespace Andreev.SixCheck

variable {K : Type*} [Field K] [CharP K 2]

theorem absTr_zero : absTr (0 : K) = 0 := by
  have h := absTr_add (0 : K) 0
  simpa using h

theorem absTr_finset {ι : Type*} (s : Finset ι) (f : ι → K) :
    absTr (∑ i in s, f i) = ∑ i in s, absTr (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [absTr_zero]
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, absTr_add, ih]

theorem absTr_scale (x : ZMod 2) (c z : K) :
    liftBit x * absTr (c * z) = absTr (c * (liftBit x * z)) := by
  have cases : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
  rcases cases x with rfl | rfl <;> simp [absTr_zero]

theorem packed_trace_eval (a b : K) (ha : a^10 = a^3+1) (hb : b^2 + b = a^7)
    {w m t : ℕ} (hw : m*20 + t = w) (v : PairPlane) (rhs : ℕ) (u : PairPlane)
    (x : Fin (m*20) → ZMod 2) (i : ℕ) (hi : i < w) :
    liftBit (E (t := t) (sixPack w v rhs m u) x i) =
      absTr (kval a b (u.read i) * (sixPolynomial a b x).eval (kval a b (v.read i))) := by
  rw [E, hw, map_sum, sixPolynomial_eval, Finset.mul_sum, absTr_finset]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_mul, sixPack_bit a b ha hb v rhs m u hi j.isLt, absTr_scale]

theorem six_trace_eval (a b : K) (ha : a^10 = a^3+1) (hb : b^2 + b = a^7)
    (x : Fin (90*20) → ZMod 2) (i : ℕ) (hi : i < 1807) :
    liftBit (E (t := 7) sixStart x i) =
      absTr (kval a b (scaleWords.read i) *
        (sixPolynomial a b x).eval (kval a b (siteWords.read i))) := by
  rw [← six_start_eq]
  exact packed_trace_eval a b ha hb rfl siteWords rightWords scaleWords x i hi

#print axioms absTr_zero
#print axioms absTr_finset
#print axioms absTr_scale
#print axioms packed_trace_eval
#print axioms six_trace_eval

end Andreev.SixCheck
