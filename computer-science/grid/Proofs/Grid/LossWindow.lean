import Grid.Dual
import Grid.Estimates

/-! The finite-window tail bound for sets of allowed translations. -/

namespace Grid
open Finset

variable {G : Type} [AddCommGroup G] [DecidableEq G]

/-- Number of cells lost when every translate prescribed by the shape must fit. -/
def windowLoss (X T : Finset G) : ℕ := X.card - (fits X T).card

private theorem card_prefix [LinearOrder G] (X : Finset G) (k : ℕ) :
    (X.filter (fun y => (X.filter (fun x => x < y)).card ≤ k)).card ≤ k+1 := by
  classical
  let P := X.filter (fun y => (X.filter (fun x => x < y)).card ≤ k)
  change P.card ≤ k+1
  by_cases hn : P.Nonempty
  · let y := P.max' hn
    have hy : y ∈ P := max'_mem P hn
    have hyk : (X.filter (fun x => x < y)).card ≤ k := (mem_filter.mp hy).2
    have hsub : P ⊆ insert y (X.filter (fun x => x < y)) := by
      intro x hx
      rcases lt_or_eq_of_le (le_max' P x hx) with hlt | he
      · exact mem_insert_of_mem (mem_filter.mpr ⟨(mem_filter.mp hx).1, hlt⟩)
      · exact mem_insert.mpr (Or.inl he)
    calc
      _ ≤ (insert y (X.filter (fun x => x < y))).card := card_le_card hsub
      _ = (X.filter (fun x => x < y)).card+1 := card_insert_of_not_mem (by simp)
      _ ≤ _ := Nat.succ_le_succ hyk
  · have h : P = ∅ := by simpa [nonempty_iff_ne_empty] using hn
    simp [h]

/-- The first admissible translate of each low-loss shape lies in a shared
prefix and has the same number of cells as its shape. -/
private theorem windowPrefix_encoding (X : Finset G) (o : Anchor G) (ord : LinearOrder G)
    (hadd : letI := ord; ∀ x y v : G, x < y → x+v < y+v)
    (S : Finset (Finset G)) (hS : S ⊆ shapes o X) (k : ℕ) :
    ∃ P : Finset G, P.card ≤ k+1 ∧ ∃ f : Finset G → Finset G,
      (∀ T ∈ S.filter (fun T => windowLoss X T ≤ k), f T ⊆ P ∧ (f T).card = T.card) ∧
      (∀ A ∈ S.filter (fun T => windowLoss X T ≤ k),
        ∀ B ∈ S.filter (fun T => windowLoss X T ≤ k), f A = f B → A = B) := by
  letI := ord
  classical
  let P := X.filter (fun y => (X.filter (fun x => x < y)).card ≤ k)
  let place := fun T : Finset G => if h : (fits X T).Nonempty then (fits X T).min' h else 0
  have place_mem {T : Finset G} (h : (fits X T).Nonempty) : place T ∈ fits X T := by
    simpa [place, h] using min'_mem (fits X T) h
  have place_le {T : Finset G} (h : (fits X T).Nonempty) {z : G} (hz : z ∈ fits X T) :
      place T ≤ z := by
    simpa [place, h] using min'_le (fits X T) z hz
  have hprefix : ∀ T ∈ S.filter (fun T => windowLoss X T ≤ k),
      shift T (place T) ∈ P.powerset := by
    intro T ht
    obtain ⟨hS', hk⟩ := mem_filter.mp ht
    obtain ⟨hn, _, hf⟩ := mem_shapes.mp (hS hS')
    apply mem_powerset.mpr
    intro a ha
    obtain ⟨u, hu, rfl⟩ := mem_image.mp ha
    let before := X.filter (fun x => x < u + place T)
    have hsub : shift (fits X T) u ⊆ X := by
      intro x hx
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
      rw [add_comm]
      exact (fits_iff hn).mp hz (shifted hu z)
    have hdis : Disjoint before (shift (fits X T) u) := by
      apply disjoint_left.mpr
      intro x hb hx
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
      have hh := (mem_filter.mp hb).2
      have hz' : place T ≤ z := place_le hf hz
      have hmono : StrictMono (fun a : G => a+u) := fun a b hab => hadd a b u hab
      rw [add_comm u (place T)] at hh
      exact (not_lt_of_ge (hmono.monotone hz')) hh
    have hcard := card_le_card (union_subset (filter_subset _ _) hsub :
        before ∪ shift (fits X T) u ⊆ X)
    rw [card_union_of_disjoint hdis, shift_card] at hcard
    change X.card - (fits X T).card ≤ k at hk
    exact mem_filter.mpr ⟨(fits_iff hn).mp (place_mem hf) (shifted hu _), by
      change before.card ≤ k
      omega⟩
  have hinj : ∀ A ∈ S.filter (fun T => windowLoss X T ≤ k),
      ∀ B ∈ S.filter (fun T => windowLoss X T ≤ k), shift A (place A) = shift B (place B) →
        A = B := by
    intro A ha B hb h
    obtain ⟨hane, haz, _⟩ := mem_shapes.mp (hS (mem_filter.mp ha).1)
    obtain ⟨hbne, hbz, _⟩ := mem_shapes.mp (hS (mem_filter.mp hb).1)
    have he := congrArg o.norm h
    rw [o.norm_shift hane, o.norm_shift hbne] at he
    simpa [Anchor.norm, haz, hbz] using he
  exact ⟨P,card_prefix X k,fun T => shift T (place T),
    fun T hT => ⟨mem_powerset.mp (hprefix T hT),shift_card _ _⟩,hinj⟩

/-- At most 2^(k+1) translation classes have loss at most k. -/
theorem lossWindow_prefix (X : Finset G) (o : Anchor G) (ord : LinearOrder G)
    (hadd : letI := ord; ∀ x y v : G, x < y → x+v < y+v)
    (S : Finset (Finset G)) (hS : S ⊆ shapes o X) (k : ℕ) :
    (S.filter (fun T => windowLoss X T ≤ k)).card ≤ 2^(k+1) := by
  obtain ⟨P,hP,f,hmap,hinj⟩ := windowPrefix_encoding X o ord hadd S hS k
  calc
    _ ≤ P.powerset.card := card_le_card_of_inj_on f
      (fun T hT => mem_powerset.mpr (hmap T hT).1) hinj
    _ = 2^P.card := card_powerset P
    _ ≤ _ := Nat.pow_le_pow_right (by decide) hP

/-- The same encoding counts classes of a specified cardinality by binomial
coefficients. In particular two-point shapes encode positive displacements. -/
theorem lossWindow_prefix_card (X : Finset G) (o : Anchor G) (ord : LinearOrder G)
    (hadd : letI := ord; ∀ x y v : G, x < y → x+v < y+v)
    (S : Finset (Finset G)) (hS : S ⊆ shapes o X) (r : ℕ)
    (hr : ∀ T ∈ S, T.card = r) (k : ℕ) :
    (S.filter (fun T => windowLoss X T ≤ k)).card ≤ (k+1).choose r := by
  obtain ⟨P,hP,f,hmap,hinj⟩ := windowPrefix_encoding X o ord hadd S hS k
  calc
    _ ≤ (P.powersetCard r).card := card_le_card_of_inj_on f (fun T hT =>
      mem_powersetCard.mpr ⟨(hmap T hT).1,(hmap T hT).2.trans (hr T (mem_filter.mp hT).1)⟩) hinj
    _ = P.card.choose r := card_powersetCard r P
    _ ≤ _ := Nat.choose_le_choose r hP

/-- Finite summation by parts with a pointwise upper bound on the cumulative
count. Raising the minimum exponent from k to k+1 changes precisely the
terms counted at k, each by (1-x)x^k. -/
theorem finite_tail_bound {α : Type} (S : Finset α) (loss : α → ℕ) {x : ℚ}
    (hx : 0 ≤ x) (hx' : x ≤ 1) (H m : ℕ) (hmH : m ≤ H)
    (hlo : ∀ T ∈ S, m ≤ loss T) (hhi : ∀ T ∈ S, loss T ≤ H)
    (A C : ℕ → ℚ) (hprefix : ∀ k, ((S.filter (fun T => loss T ≤ k)).card:ℚ) ≤ A k)
    (hbase : A H * x^H ≤ C H)
    (hbudget : ∀ k, C (k+1) + A k*((1-x)*x^k) ≤ C k) :
    (∑ T ∈ S, x^loss T) ≤ C m := by
  let F := fun k : ℕ => ∑ T ∈ S, x^(max k (loss T))
  have hstep (k : ℕ) :
      F k = F (k+1) + ((S.filter (fun T => loss T ≤ k)).card:ℚ)*((1-x)*x^k) := by
    have hterm (T : α) : x^(max k (loss T)) = x^(max (k+1) (loss T)) +
        if loss T ≤ k then (1-x)*x^k else 0 := by
      by_cases h : loss T ≤ k
      · rw [if_pos h, Nat.max_eq_left h, Nat.max_eq_left (le_trans h (Nat.le_succ k)),
          pow_succ]
        ring
      · have hk : k+1 ≤ loss T := by omega
        rw [if_neg h, Nat.max_eq_right (le_trans (Nat.le_succ k) hk),
          Nat.max_eq_right hk, add_zero]
    dsimp only [F]
    rw [sum_congr rfl (fun T _ => hterm T), sum_add_distrib, ← sum_filter, sum_const,
      nsmul_eq_mul]
  have hF : F H ≤ C H := by
    have hs := hprefix H
    rw [filter_eq_self.mpr hhi] at hs
    calc
      F H = (S.card:ℚ)*x^H := by
        dsimp only [F]
        rw [sum_congr rfl (fun T ht => congrArg (fun i : ℕ => x^i)
          (Nat.max_eq_left (hhi T ht))), sum_const, nsmul_eq_mul]
      _ ≤ A H*x^H := mul_le_mul_of_nonneg_right hs (pow_nonneg hx H)
      _ ≤ C H := hbase
  have bound : F m ≤ C m := by
    apply Nat.decreasingInduction (P := fun k => F k ≤ C k) _ hmH hF
    intro k hk
    rw [hstep k]
    apply le_trans _ (hbudget k)
    exact add_le_add hk
      (mul_le_mul_of_nonneg_right (hprefix k) (mul_nonneg (sub_nonneg.mpr hx') (pow_nonneg hx k)))
  calc
    _ = F m := sum_congr rfl (fun T ht => by rw [Nat.max_eq_right (hlo T ht)])
    _ ≤ _ := bound

/-- The window-loss tail on any finite subfamily with all losses at least m.
Loss is computed from the actual placement set, independently of the anchor. -/
theorem lossWindow_tail (X : Finset G) (o : Anchor G) (ord : LinearOrder G)
    (hadd : letI := ord; ∀ x y v : G, x < y → x+v < y+v)
    (S : Finset (Finset G)) (hS : S ⊆ shapes o X) (m : ℕ)
    (hm : ∀ T ∈ S, m ≤ X.card - (fits X T).card) :
    (∑ T ∈ S, (1/3:ℚ)^(X.card - (fits X T).card)) ≤ 4*(2/3:ℚ)^m := by
  have hp (k : ℕ) : (1/3:ℚ)^k * 2^(k+1) = 2*(2/3:ℚ)^k := by
    rw [pow_succ (2:ℚ), ← mul_assoc, ← mul_pow]
    ring_nf
  refine finite_tail_bound S (windowLoss X) (x:=1/3) (by norm_num) (by norm_num)
    (max m X.card) m (le_max_left _ _) hm ?_ (fun k => (2:ℚ)^(k+1))
    (fun k => 4*(2/3:ℚ)^k) ?_ ?_ ?_
  · intro T _
    exact (Nat.sub_le _ _).trans (le_max_right _ _)
  · intro k
    change ((S.filter (fun T => windowLoss X T ≤ k)).card:ℚ) ≤ (2:ℚ)^(k+1)
    exact_mod_cast lossWindow_prefix X o ord hadd S hS k
  · rw [mul_comm, hp]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  · intro k
    dsimp only
    calc
      _ = 4*(2/3:ℚ)^k := by
        rw [show (1:ℚ)-1/3 = 2/3 from by norm_num,
          mul_left_comm ((2:ℚ)^(k+1)), mul_comm ((2:ℚ)^(k+1)), hp, pow_succ]
        ring
      _ ≤ _ := le_rfl

end Grid
