import RootSource

namespace Andreev.Bit

/-- A Boolean update determined by strict prefixes has a unique fixed point. -/
theorem of_prefix {n : ℕ} (F : (Fin n → Bool) → Fin n → Bool)
    (prefix_eq : ∀ (S T : Fin n → Bool) (j : Fin n),
      (∀ i, i < j → S i = T i) → F S j = F T j) :
    ∃! S : Fin n → Bool, ∀ j, S j = F S j := by
  let step (k : ℕ) : Fin n → Bool := Nat.rec (fun _ => false) (fun _ S => F S) k
  have stable (k : ℕ) (j : Fin n) (hj : j.val < k) : step k j = step (k + 1) j := by
    induction k generalizing j with
    | zero => omega
    | succ k ih =>
      change F (step k) j = F (step (k + 1)) j
      apply prefix_eq
      intro i hi
      exact ih i (Nat.lt_of_lt_of_le hi (Nat.le_of_lt_succ hj))
  have fixed (j : Fin n) : step n j = F (step n) j := stable n j j.isLt
  refine ⟨step n, fixed, ?_⟩
  intro T hT
  have agree (k : ℕ) (j : Fin n) (hj : j.val < k) : T j = step n j := by
    induction k generalizing j with
    | zero => omega
    | succ k ih =>
      rw [hT j, fixed j]
      apply prefix_eq
      intro i hi
      exact ih i (Nat.lt_of_lt_of_le hi (Nat.le_of_lt_succ hj))
  exact funext fun j => agree n j j.isLt

theorem root_unique (d : ℕ) {s : ℕ} (x : Fin s → Bool)
    (g : ℕ → Bool → Bool → Bool) (P : PortNetwork) :
    ∃! S : Fin (portWidth d) → Bool, RootEq x g P S := by
  apply of_prefix (fun S j => rootSource x g (P.route d 0 S) j)
  intro S T j agree
  by_cases hData : j.val / 4 < s
  · simp only [rootSource, dif_pos hData]
  by_cases hArg : j.val % 4 < 2
  · simpa only [rootSource, dif_neg hData, if_pos hArg] using
      P.route_eq_of_prefix d 0 j S T agree
  by_cases hOutput : j.val % 4 = 2
  · simp only [rootSource, dif_neg hData, if_neg hArg, dif_pos hOutput]
    have first : (⟨4 * (j.val / 4), by omega⟩ : Fin (portWidth d)) < j := by
      change 4 * (j.val / 4) < j.val
      omega
    have second : (⟨4 * (j.val / 4) + 1, by omega⟩ : Fin (portWidth d)) < j := by
      change 4 * (j.val / 4) + 1 < j.val
      omega
    rw [P.route_eq_of_prefix d 0 _ S T (fun i hi => agree i (lt_trans hi first)),
      P.route_eq_of_prefix d 0 _ S T (fun i hi => agree i (lt_trans hi second))]
  · simp only [rootSource, dif_neg hData, if_neg hArg, dif_neg hOutput]

#print axioms of_prefix
#print axioms root_unique

end Andreev.Bit
