import SixAddresses
import SixTraceEval

namespace Andreev.SixCheck

open scoped BigOperators

private theorem eval_sum {n t d : ℕ} (M : ℕ) (u : Fin d → ZMod 2)
    (basis : Fin d → Fin n → ZMod 2) (i : ℕ) :
    E (t := t) M (fun k => ∑ j : Fin d, u j * basis j k) i =
      ∑ j : Fin d, u j * E (t := t) M (basis j) i := by
  simp only [E, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

/-- An injective prefix determines the response on every combination
of the given right-hand sides. -/
theorem blend_of_basis {n t d : ℕ} (M : ℕ) (rhs response : Fin d → ℕ)
    (hbij : Function.Bijective
      (fun x : Fin n → ZMod 2 => fun i : Fin n => E (t := t) M x i.val))
    (hresponse : ∀ (j : Fin d) (x : Fin n → ZMod 2),
      (∀ i : Fin n, E (t := t) M x i.val = wt (rhs j) i.val) →
        ∀ l : Fin t, E (t := t) M x (n + l.val) = wt (response j) l.val)
    (u : Fin d → ZMod 2) (x : Fin n → ZMod 2)
    (hx : ∀ i : Fin n, E (t := t) M x i.val = ∑ j : Fin d, u j * wt (rhs j) i.val) :
    ∀ l : Fin t, E (t := t) M x (n + l.val) = ∑ j : Fin d, u j * wt (response j) l.val := by
  have preimage (j : Fin d) : ∃ y : Fin n → ZMod 2,
      ∀ i : Fin n, E (t := t) M y i.val = wt (rhs j) i.val := by
    obtain ⟨y, hy⟩ := hbij.2 (fun i : Fin n => wt (rhs j) i.val)
    exact ⟨y, congrFun hy⟩
  choose basis hbasis using preimage
  have hx_eq : x = fun k => ∑ j : Fin d, u j * basis j k := by
    apply hbij.1
    funext i
    change E (t := t) M x i.val =
      E (t := t) M (fun k => ∑ j : Fin d, u j * basis j k) i.val
    rw [hx i, eval_sum]
    simp only [hbasis]
  intro l
  rw [hx_eq, eval_sum]
  simp only [hresponse _ _ (hbasis _) l]

theorem six_blend (u : Fin 9 → ZMod 2) (x : Fin 1800 → ZMod 2)
    (hx : ∀ i : Fin 1800, E (t := 7) sixStart x i.val = ∑ j : Fin 9, u j * wt (rhsCode j.val) i.val) :
    ∀ l : Fin 7, E (t := 7) sixStart x (1800+l.val) = ∑ j : Fin 9, u j * wt (sixResponse j) l.val := by
  have suffix : sixStart >>> (1807 * (90 * 20)) = rightWords := by
    rw [← six_start_eq]
    exact sixPack_tail 1807 siteWords rightWords 90 scaleWords
  have rhs_eq (j : Fin 9) : packedRow 1807 sixStart (1800+j.val) = rhsCode j.val :=
    (packed_tail 1807 (90 * 20) sixStart j.val).trans (by rw [suffix, packedRow_rightWords_eq])
  refine blend_of_basis sixStart (fun j => rhsCode j.val) sixResponse six_certificate.1 ?_ u x hx
  intro j y hy
  exact six_certificate.2 j y (fun i => (hy i).trans (congrArg (fun r => wt r i.val) (rhs_eq j).symm))

end Andreev.SixCheck

#print axioms Andreev.SixCheck.blend_of_basis
#print axioms Andreev.SixCheck.six_blend
