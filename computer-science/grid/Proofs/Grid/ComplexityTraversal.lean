import Grid.ComplexityRecognition
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Appendix A. Prefix bounds, the probe partition and the survival invariant

The layer charge counts all retained prefixes with multiplicity across target
weights. The running-cost lemma converts any fixed polynomial setup bound to
a uniform exponential expression. The finite-set representation of a bitset
is extensional. The per-vertex constant cost is a property of the word model.
-/
namespace Grid.Recognition
open Finset

def layerCharge (n : ℕ) := ∑ j ∈ range (n+1), 2^j * (n+1-j)

theorem layerCharge_succ (n : ℕ) : layerCharge (n+1) = 2*layerCharge n + (n+2) := by
  unfold layerCharge
  rw [sum_range_succ', mul_sum]
  simp only [pow_zero,Nat.sub_zero,one_mul,Nat.add_sub_add_right]
  congr 1
  apply sum_congr rfl
  intro j _
  rw [pow_succ]
  ring

theorem layerCharge_exact (n : ℕ) : layerCharge n + n + 3 = 4*2^n := by
  induction n with
  | zero => simp [layerCharge]
  | succ n ih =>
    rw [layerCharge_succ, pow_succ]
    omega

theorem layerCharge_lt (n : ℕ) : layerCharge n < 4*2^n := by
  have := layerCharge_exact n
  omega

theorem allowedWeights (n j w k : ℕ) (hj : j ≤ n) (_hw : w ≤ j) :
    w ≤ k ∧ k ≤ w + n - j ↔ ∃ r ∈ range (n+1-j), k = w+r := by
  simp only [mem_range]
  constructor
  · intro h
    exact ⟨k-w,by omega,by omega⟩
  · rintro ⟨r,hr,rfl⟩
    omega

theorem layerCharge_bound (n : ℕ) (visits : (j : ℕ) → (Fin j → Bool) → ℕ)
    (hv : ∀ j ≤ n, ∀ x, visits j x ≤ n+1-j) :
    ∑ j ∈ range (n+1), ∑ x, visits j x < 4*2^n := by
  refine lt_of_le_of_lt ?_ (layerCharge_lt n)
  unfold layerCharge
  refine sum_le_sum (fun j hj => ?_)
  have h : j ≤ n := Nat.le_of_lt_succ (mem_range.mp hj)
  have hc : ∑ _x : Fin j → Bool, (n+1-j) = 2^j*(n+1-j) := by
    simp [Fintype.card_fun]
  rw [← hc]
  exact sum_le_sum (fun x _ => hv j h x)

def vertices : ℕ → ℕ
  | 0 => 1
  | n+1 => 2 * vertices n + 1

theorem vertices_exact (n : ℕ) : vertices n + 1 = 2^(n+1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [vertices,pow_succ]
    omega

theorem n_le_two_pow (n : ℕ) : n+1 ≤ 2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ]
    omega

theorem absorb_polynomial (n k : ℕ) : n^k ≤ k^k*2^n := by
  by_cases hk : k = 0
  · rw [hk,pow_zero,pow_zero,one_mul]
    exact (Nat.le_add_left _ _).trans (n_le_two_pow n)
  have hk' : 0 < k := Nat.pos_of_ne_zero hk
  have ht := Nat.div_add_mod n k
  have hm := Nat.mod_lt n hk'
  have hn : n ≤ k * (n / k + 1) := by
    rw [Nat.mul_add,Nat.mul_one]
    omega
  calc
    _ ≤ (k * 2^(n/k))^k :=
      Nat.pow_le_pow_left (hn.trans (Nat.mul_le_mul_left k (n_le_two_pow (n/k)))) _
    _ = k^k*2^(n/k*k) := by rw [mul_pow,pow_mul]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self n k))

theorem operation_bound (d n c k : ℕ) :
    d + c*n^k + c*layerCharge n + c*vertices n ≤
      d + c*(k^k + 6) * 2^n := by
  have hv := vertices_exact n
  rw [pow_succ] at hv
  have h : n^k + layerCharge n + vertices n ≤ (k^k + 6) * 2^n := by
    rw [Nat.add_mul]
    have := absorb_polynomial n k
    have := layerCharge_lt n
    omega
  rw [Nat.mul_assoc c (k^k + 6)]
  have hc := Nat.mul_le_mul_left c h
  rw [Nat.mul_add,Nat.mul_add] at hc
  omega

variable {G : Type} [AddCommGroup G] [DecidableEq G]
variable {X A B T E : Finset G}

def testsBit (A B E : Finset G) (i v : G) : Prop :=
  (i ∈ shift A v → i ∈ E) ∧ (i ∈ shift B v → i ∉ E)

noncomputable def survivors (A B T E : Finset G) (l : List G) : Finset G := by
  classical
  exact l.foldr (fun i S => S.filter (testsBit A B E i)) T

theorem survivors_iff (A B T E : Finset G) (l : List G) (v : G) :
    v ∈ survivors A B T E l ↔ v ∈ T ∧ ∀ i ∈ l, testsBit A B E i v := by
  classical
  induction l with
  | nil => simp [survivors]
  | cons i l ih =>
    change v ∈ (survivors A B T E l).filter (testsBit A B E i) ↔ _
    simp only [mem_filter,ih,List.mem_cons,or_imp,forall_and,forall_eq]
    exact ⟨fun h => ⟨h.1.1,h.2,h.1.2⟩,fun h => ⟨⟨h.1,h.2.2⟩,h.2.1⟩⟩

theorem survivors_final (h : Valid X A B T) (E : Finset G) :
    (survivors A B T E X.toList).Nonempty ↔ Grid.Search A B T E := by
  constructor
  · rintro ⟨v,hv⟩
    obtain ⟨ht,hc⟩ := (survivors_iff A B T E _ v).mp hv
    refine ⟨v,ht,?_,disjoint_left.mpr ?_⟩
    · intro i hi
      exact (hc i (mem_toList.mpr (h.black ht hi))).1 hi
    · intro i hi
      exact (hc i (mem_toList.mpr (h.white ht hi))).2 hi
  · rintro ⟨v,hv,ha,hb⟩
    exact ⟨v,(survivors_iff A B T E _ v).mpr ⟨hv,fun _ _ =>
      ⟨fun hi => ha hi,fun hi => disjoint_left.mp hb hi⟩⟩⟩

/-- An extensional probe plan with lower weight p and upper weight q.
Within each part the order can be chosen by the traversal. When p = q
all larger weights go to the second pass and the third pass is empty. -/
noncomputable def probes (X : Finset G) (p q : ℕ) : List (Finset G) :=
  (X.powerset.filter (fun E => E.card ≤ p)).toList ++
    (X.powerset.filter (fun E => p < E.card ∧ q ≤ E.card)).toList ++
    (X.powerset.filter (fun E => p < E.card ∧ E.card < q)).toList

theorem probes_once (X : Finset G) (p q : ℕ) : (probes X p q).Nodup := by
  unfold probes
  simp only [List.nodup_append,Finset.nodup_toList,List.disjoint_left,List.mem_append,
    mem_toList, mem_filter, true_and]
  constructor
  · intro E he he'
    omega
  · intro E he he'
    omega

theorem probes_cover (X : Finset G) (p q : ℕ) (E : Finset G) :
    E ∈ probes X p q ↔ E ⊆ X := by
  simp only [probes,List.mem_append,mem_toList,mem_filter,mem_powerset]
  by_cases h : E ⊆ X <;> simp [h]
  omega

theorem probes_count (X : Finset G) (p q : ℕ) : (probes X p q).length = 2^X.card := by
  have hh : (probes X p q).toFinset = X.powerset := by
    ext E
    rw [List.mem_toFinset, probes_cover, mem_powerset]
  rw [← List.toFinset_card_of_nodup (probes_once X p q), hh,card_powerset]

end Grid.Recognition

