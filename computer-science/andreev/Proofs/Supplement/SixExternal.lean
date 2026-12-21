import SixFill
import SixAddresses
import SixFactors

namespace Andreev.SixCheck

open PairPlane

def parallelProduct (w : ℕ) (u : PairPlane) : List ℕ → PairPlane
  | [] => fill w 1
  | t::ts => (u.add (fill w t)).mul (parallelProduct w u ts)

variable {K : Type*} [Field K] [CharP K 2]

theorem parallel_product (a b : K) (ha : a^10 = a^3+1) (hb : b^2 + b = a^7)
    {w : ℕ} (u : PairPlane) (ts : List ℕ) (ht : ∀ t ∈ ts, t < 1048576)
    (i : ℕ) (hi : i < w) :
    kval a b ((parallelProduct w u ts).read i) =
      siteProduct a b (kval a b (u.read i)) ts := by
  induction ts with
  | nil => rw [parallelProduct, read_fill w 1 i hi (by decide), kval_one]; rfl
  | cons t ts ih =>
    rw [parallelProduct, val_mul a b ha hb, val_add, read_fill w t i hi (ht t (by simp)),
      ih (fun s hs => ht s (List.mem_cons_of_mem _ hs))]
    simp only [siteProduct, List.map_cons, List.prod_cons]

private noncomputable def den := parallelProduct 1807 siteWords sixT

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem den_ok :
    (scaleWords.mul (den.mul den)).mask externalMask =
      (fill 1807 1).mask externalMask := rfl

theorem external_scale (a b : K) (ha : a^10 = a^3+1) (hb : b^2 + b = a^7) (i : ℕ)
    (hi : 620 ≤ i ∧ i < 1800 ∨ i = 1806) :
    kval a b (scaleWords.read i) * (siteProduct a b (kval a b (sixSite i)) sixT)^2 = 1 := by
  have hw : i < 1807 := by omega
  have h := externalMask_bit i hi
  have e := congrArg (fun u : PairPlane => kval a b (u.read i)) den_ok
  dsimp only at e
  rw [read_mask _ _ i h, read_mask _ _ i h, read_fill _ _ _ hw (by decide), kval_one,
    val_mul a b ha hb, val_mul a b ha hb, ← sq, den,
    parallel_product a b ha hb siteWords sixT (fun _ ht => sixT_lt ht) i hw,
    siteWords_read_eq i hw] at e
  exact e

#print axioms parallel_product
#print axioms external_scale

end Andreev.SixCheck
