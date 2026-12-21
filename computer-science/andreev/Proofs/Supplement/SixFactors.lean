import SixSites
import SixNumber

namespace Andreev.SixCheck

noncomputable def siteProduct {K : Type*} [Field K] (a b z : K) (ts : List ℕ) : K :=
  (ts.map (fun t => z + kval a b t)).prod

private def wordProduct (x : ℕ) (ts : List ℕ) (r : ℕ) : ℕ :=
  ts.foldl (fun acc t => km (x ^^^ t) acc) r

private theorem eval_wordProduct {K : Type*} [Field K] [CharP K 2]
    (a b : K) (ha : a ^ 10 = a ^ 3 + 1) (hb : b ^ 2 + b = a ^ 7)
    (x : ℕ) (ts : List ℕ) (h : ∀ t ∈ ts, x ^^^ t < 1048576) (r : ℕ) :
    kval a b (wordProduct x ts r) =
      siteProduct a b (kval a b x) ts * kval a b r := by
  induction ts generalizing r with
  | nil => simp [wordProduct, siteProduct]
  | cons t ts ih =>
      have ht := h t (List.mem_cons_self _ _)
      have hs : ∀ u ∈ ts, x ^^^ u < 1048576 :=
        fun u hu => h u (List.mem_cons_of_mem _ hu)
      simp only [wordProduct, List.foldl_cons] at ih ⊢
      rw [ih hs, kval_km a b ha hb ht, kval_xor]
      simp only [siteProduct, List.map_cons, List.prod_cons]
      ac_rfl

private theorem eval_wordProduct_one {K : Type*} [Field K] [CharP K 2]
    (a b : K) (ha : a ^ 10 = a ^ 3 + 1) (hb : b ^ 2 + b = a ^ 7)
    (x : ℕ) (ts : List ℕ) (h : ts.all (fun t => decide (x ^^^ t < 1048576)) = true) :
    siteProduct a b (kval a b x) ts = kval a b (wordProduct x ts 1) := by
  rw [eval_wordProduct a b ha hb x ts
    (fun t ht => of_decide_eq_true (List.all_eq_true.mp h t ht)), kval_one, mul_one]

private theorem eval_low {K : Type*} [Field K] (a b : K) {n : ℕ} (h : n < 1024) :
    kval a b n = fval a n := by
  simp [kval, Nat.mod_eq_of_lt h, Nat.div_eq_of_lt h]

set_option maxHeartbeats 300000 in
set_option maxRecDepth 10000 in
private theorem first_word (j : Fin 3) :
    wordProduct j.val (sixA.erase j.val) 1 = if j.val < 2 then 436 else 70 := by
  have hj : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 := by omega
  rcases hj with hj | hj | hj <;> rw [hj] <;> decide

theorem first_product {K : Type*} [Field K] [CharP K 2] (a b : K)
    (ha : a ^ 10 = a ^ 3 + 1) (hb : b ^ 2 + b = a ^ 7) (j : Fin 3) :
    siteProduct a b (kval a b j.val) (sixA.erase j.val) =
      fval a (if j.val < 2 then 436 else 70) := by
  have bounds : (sixA.erase j.val).all (fun t => decide (j.val ^^^ t < 1048576)) = true := by
    have hj : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 := by omega
    rcases hj with hj | hj | hj <;> rw [hj] <;> decide
  rw [eval_wordProduct_one a b ha hb _ _ bounds, first_word, eval_low]
  split <;> decide

set_option maxHeartbeats 300000 in
set_option maxRecDepth 10000 in
private theorem base_word : km (wordProduct 0 sixB 1) 575 = 1 := by decide

set_option maxRecDepth 10000 in
theorem base_product {K : Type*} [Field K] [CharP K 2] (a b : K)
    (ha : a ^ 10 = a ^ 3 + 1) (hb : b ^ 2 + b = a ^ 7) :
    siteProduct a b 0 sixB * fval a 575 = 1 := by
  have hw : wordProduct 0 sixB 1 < 1048576 := by decide
  rw [← kval_zero a b, eval_wordProduct_one a b ha hb _ _ (by decide),
    ← eval_low a b (by decide : 575 < 1024), ← kval_km a b ha hb hw, base_word, kval_one]

end Andreev.SixCheck

#print axioms Andreev.SixCheck.first_product
#print axioms Andreev.SixCheck.base_product
