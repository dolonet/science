import Grid.LBankCompare

/-! A closed implementation of every binary operation. -/
namespace Grid.LBank
open Closed Code Closed.Register Closed.Macro
open Grid.Register (Expr Op)
open Grid.Register.RSpace (Small allowance need depth allowance_base)
variable {r b : ℕ}

def extreme (a j : ℕ) : Script r :=
  compareAt a j .le ≫ₛ ifPred (cmp r).flag .skip (copyLimited (reg j) (reg a))

theorem min_spec {j : ℕ} (hj : j < r) (hne : j ≠ b) :
    Realizes (extreme (r:=r) b j) b j min := by
  intro src w v hw hv hb _
  obtain ⟨u,hu,hs,hq,he⟩ := compare_spec src w v hw hv b j .le
  by_cases h : v (reg b) ≤ v (reg j)
  · rw [min_eq_left h]
    refine ⟨u,hu,hs.down hb.le,hs b hb,he.seq ?_⟩
    apply branch_flag src w u hw _ _ hq
    simpa [Rel.test,h] using (Eval.skip (bank src w u))
  · rw [min_eq_right (le_of_not_ge h)]
    refine ⟨_,updates_fit hu (reg b) _ (hu (reg j)),
      (hs.down hb.le).trans (Same.write _ hb le_rfl _),?_,he.seq ?_⟩
    · simpa using hs j hj
    · apply branch_flag src w u hw _ _ hq
      simpa only [Rel.test,decide_eq_false h,Bool.false_eq_true,if_false] using
        copy_changes src w u (reg_ne hj hb hne)

def maximum (a j : ℕ) : Script r :=
  compareAt j a .le ≫ₛ ifPred (cmp r).flag .skip (copyLimited (reg j) (reg a))

theorem max_spec {j : ℕ} (hj : j < r) (hne : j ≠ b) :
    Realizes (maximum (r:=r) b j) b j max := by
  intro src w v hw hv hb _
  obtain ⟨u,hu,hs,hq,he⟩ := compare_spec src w v hw hv j b .le
  by_cases h : v (reg j) ≤ v (reg b)
  · rw [max_eq_left h]
    refine ⟨u,hu,hs.down hb.le,hs b hb,he.seq ?_⟩
    apply branch_flag src w u hw _ _ hq
    simpa [Rel.test,h] using (Eval.skip (bank src w u))
  · rw [max_eq_right (le_of_not_ge h)]
    refine ⟨_,updates_fit hu (reg b) _ (hu (reg j)),
      (hs.down hb.le).trans (Same.write _ hb le_rfl _),?_,he.seq ?_⟩
    · simpa using hs j hj
    · apply branch_flag src w u hw _ _ hq
      simpa only [Rel.test,decide_eq_false h,Bool.false_eq_true,if_false] using
        copy_changes src w u (reg_ne hj hb hne)

theorem operation (o : Op) {j : ℕ} (hj : j < r) (hne : j ≠ b) :
    ∃ p : Script r, Realizes p b j o.run := by
  cases o with
  | plus => exact ⟨_,plus_spec _ _⟩
  | minus => exact ⟨_,minus_spec _ _⟩
  | times => exact ⟨_,mul_spec _ _⟩
  | quot => exact ⟨_,divMod_spec false _ _⟩
  | rem => exact ⟨_,divMod_spec true _ _⟩
  | eq => exact ⟨_,rel_spec .eq _ _⟩
  | le => exact ⟨_,rel_spec .le _ _⟩
  | lt => exact ⟨_,rel_spec .lt _ _⟩
  | largest => exact ⟨_,max_spec hj hne⟩
  | smallest => exact ⟨_,min_spec hj hne⟩

end Grid.LBank
