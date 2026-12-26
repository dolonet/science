import Grid.ComplexityDFS

/-! # Appendix A. Work and peak depth of the rank traversals

Each call includes the test for an empty branch. Retained internal nodes
spawn exactly two calls. The aggregate bound allows an arbitrary subset
of ranks, covering early stopping and reuse of a single occupied rank.
-/

namespace Grid.Recognition.DFS
open Finset
variable {G : Type} [AddCommGroup G] [DecidableEq G]
variable (A B T : Finset G)

theorem peak_bound (goal : Option ℕ) (l : List G) (E S : Finset G) :
    (run A B T goal l E S).peak ≤ l.length+1 := by
  induction l generalizing E S with
  | nil => rw [run]; split <;> simp [Trace.peak]
  | cons i l ih =>
    rw [run]
    split
    · rw [Trace.peak,List.length_cons]
      exact Nat.add_le_add_right (max_le (ih ..) (ih ..)) _
    · simp [Trace.peak]

theorem full_calls (l : List G) (E S : Finset G) :
    (run A B T none l E S).calls = vertices l.length := by
  induction l generalizing E S with
  | nil => rfl
  | cons i l ih =>
    simp [run,keep,Trace.calls,ih,vertices,two_mul]

theorem indicators (K : Finset ℕ) (w r : ℕ) :
    ∑ k ∈ K, (if keep (some k) w r then 1 else 0 : ℕ) ≤ r+1 := by
  rw [sum_boole]
  have hs : K.filter (fun k => keep (some k) w r) ⊆ (range (r+1)).image (fun j => w+j) := by
    intro k hk
    have hh := (mem_filter.mp hk).2
    simp [keep] at hh
    exact mem_image.mpr ⟨k-w,mem_range.mpr (by omega),by omega⟩
  exact (card_le_card hs).trans (card_image_le.trans (card_range _).le)

theorem retained_bound (K : Finset ℕ) (l : List G) (E S : Finset G) :
    ∑ k ∈ K, (run A B T (some k) l E S).retained ≤ layerCharge l.length := by
  induction l generalizing E S with
  | nil =>
    apply le_trans _ (show (0:ℕ)+1 ≤ layerCharge ([] : List G).length from by simp [layerCharge])
    refine le_trans ?_ (indicators K E.card 0)
    apply sum_le_sum
    intro k _
    rw [run]
    split <;> simp [Trace.retained]
  | cons i l ih =>
    let L (k : ℕ) := (run A B T (some k) l E (S ∩ allow A B T i false)).retained
    let R (k : ℕ) := (run A B T (some k) l (insert i E) (S ∩ allow A B T i true)).retained
    calc
      _ ≤ ∑ k ∈ K, (L k + R k + if keep (some k) E.card (l.length+1) then 1 else 0) := by
        apply sum_le_sum
        intro k _
        rw [run]
        split
        · exact le_rfl
        · exact Nat.zero_le _
      _ ≤ layerCharge l.length + layerCharge l.length + (l.length+1+1) := by
        rw [sum_add_distrib,sum_add_distrib]
        exact Nat.add_le_add (Nat.add_le_add (ih _ _) (ih _ _)) (indicators ..)
      _ = _ := by rw [List.length_cons,layerCharge_succ]; omega

theorem calls_bound (K : Finset ℕ) (l : List G) (E S : Finset G) :
    ∑ k ∈ K, (run A B T (some k) l E S).calls ≤ 2*layerCharge l.length + K.card := by
  calc
    _ ≤ ∑ k ∈ K, (2*(run A B T (some k) l E S).retained + 1) :=
      sum_le_sum (fun _ _ => Trace.call_bound _)
    _ ≤ _ := by
      rw [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,mul_one]
      exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (retained_bound ..)) _

theorem total_visits (X : Finset G) {K : Finset ℕ} (hK : K ⊆ range (X.card+1)) :
    (∑ k ∈ K, (visit X A B T (some k)).calls) + (visit X A B T none).calls
      < 10 * 2^X.card := by
  have hc := calls_bound A B T K X.toList ∅ T
  have hk := card_le_card hK
  rw [card_range] at hk
  rw [length_toList] at hc
  unfold visit
  rw [full_calls,length_toList]
  have hv := vertices_exact X.card
  rw [pow_succ] at hv
  have := layerCharge_exact X.card
  omega

theorem polynomial_setup (X : Finset G) {K : Finset ℕ} (hK : K ⊆ range (X.card+1))
    (d k c : ℕ) :
    d + c*X.card^k +
      c*((∑ j ∈ K, (visit X A B T (some j)).calls) + (visit X A B T none).calls)
    ≤ d + c*(k^k + 10) * 2^X.card := by
  have hc := total_visits A B T X hK
  have hb := Nat.add_le_add (absorb_polynomial X.card k) hc.le
  rw [← Nat.add_mul] at hb
  rw [Nat.add_assoc,← Nat.mul_add,Nat.mul_assoc c (k^k+10)]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hb) _

def ranks (n p q : ℕ) :=
  (range (n+1)).filter (fun k => k ≤ p ∨ (p < k ∧ q ≤ k))

theorem extremes (X : Finset G) (p q : ℕ) :
    (∑ k ∈ ranks X.card p q, (visit X A B T (some k)).calls) +
    (visit X A B T none).calls < 10 * 2^X.card :=
  total_visits A B T X (filter_subset _ _)

end Grid.Recognition.DFS

