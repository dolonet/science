import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Relation
import Mathlib.SetTheory.Cardinal.Finite

namespace Andreev.Marked

variable {A : Type*} [Fintype A] [DecidableEq A]

private def support (μ : A → Fin 3) : Finset A :=
  Finset.univ.filter (fun x => μ x ≠ 0)

/-- At most `m` nonzero labels, all reachable from a nonzero root within the support. -/
def Sparse (nbr : A → Finset A) (m : ℕ) (μ : A → Fin 3) : Prop :=
  (support μ).card ≤ m ∧ ∃ root ∈ support μ, ∀ y ∈ support μ,
    Relation.ReflTransGen (fun x y => x ∈ support μ ∧ y ∈ support μ ∧ y ∈ nbr x) root y

private def exposed (nbr : A → Finset A) (root : A) (μ : A → Fin 3)
    (seen : Finset A) : Finset A :=
  insert root ((seen ∩ support μ).biUnion nbr)

private theorem exposed_congr (nbr : A → Finset A) (root : A)
    {μ ν : A → Fin 3} {seen : Finset A} (agree : ∀ x ∈ seen, μ x = ν x) :
    exposed nbr root μ seen = exposed nbr root ν seen := by
  have hs : seen ∩ support μ = seen ∩ support ν := by
    ext x
    simp only [Finset.mem_inter, support, Finset.mem_filter, Finset.mem_univ, true_and]
    exact and_congr_right (fun hx => by rw [agree x hx])
  simp only [exposed, hs]

private theorem exposed_mono (nbr : A → Finset A) (root : A) (μ : A → Fin 3)
    {s t : Finset A} (hst : s ⊆ t) : exposed nbr root μ s ⊆ exposed nbr root μ t := by
  exact Finset.insert_subset_insert root (Finset.biUnion_subset_biUnion_of_subset_left nbr
    (Finset.inter_subset_inter hst Finset.Subset.rfl))

private theorem exposed_card (nbr : A → Finset A) {D m : ℕ}
    (hD : ∀ x, (nbr x).card ≤ D) {μ : A → Fin 3} (hμ : (support μ).card ≤ m)
    (root : A) (seen : Finset A) : (exposed nbr root μ seen).card ≤ 1 + D * m := by
  have hcount := Finset.card_biUnion_le_card_mul (seen ∩ support μ) nbr D (fun x _ => hD x)
  have hsize := (Finset.card_le_card (Finset.inter_subset_right seen (support μ))).trans hμ
  have hmul := Nat.mul_le_mul_right D hsize
  have hroot := Finset.card_insert_le root ((seen ∩ support μ).biUnion nbr)
  rw [Nat.mul_comm D m]
  unfold exposed
  omega

private theorem support_subset_of_closed (nbr : A → Finset A) {μ : A → Fin 3}
    {root : A} {seen : Finset A}
    (reach : ∀ y ∈ support μ, Relation.ReflTransGen
      (fun x y => x ∈ support μ ∧ y ∈ support μ ∧ y ∈ nbr x) root y)
    (closed : exposed nbr root μ seen ⊆ seen) : support μ ⊆ seen := by
  intro y hy
  induction reach y hy with
  | refl => exact closed (Finset.mem_insert_self _ _)
  | tail _ step ih =>
    exact closed (Finset.mem_insert_of_mem
      (Finset.mem_biUnion.mpr ⟨_, Finset.mem_inter.mpr ⟨ih step.1, step.1⟩, step.2.2⟩))

private def pick [LinearOrder A] (pending : Finset A) : Option A :=
  if h : pending.Nonempty then some (pending.min' h) else none

private theorem mem_of_pick [LinearOrder A] {pending : Finset A} {x : A}
    (h : pick pending = some x) : x ∈ pending := by
  unfold pick at h
  split at h
  · exact (Option.some.inj h) ▸ Finset.min'_mem _ _
  · contradiction

private theorem empty_of_pick [LinearOrder A] {pending : Finset A}
    (h : pick pending = none) : pending = ∅ := by
  unfold pick at h
  split at h
  · contradiction
  · exact Finset.not_nonempty_iff_eq_empty.mp ‹_›

-- The next address depends only on the previous answers. Pad an exhausted scan with zeros.
private def answers [LinearOrder A] (nbr : A → Finset A) (root : A) (μ : A → Fin 3) :
    (fuel : ℕ) → Finset A → Fin fuel → Fin 3
  | 0, _ => Fin.elim0
  | fuel + 1, seen =>
    match pick (exposed nbr root μ seen \ seen) with
    | none => fun _ => 0
    | some x => Fin.cases (μ x) (answers nbr root μ fuel (insert x seen))

private theorem eq_of_closed (nbr : A → Finset A) {μ ν : A → Fin 3}
    {root : A} {seen : Finset A}
    (reachμ : ∀ y ∈ support μ, Relation.ReflTransGen
      (fun x y => x ∈ support μ ∧ y ∈ support μ ∧ y ∈ nbr x) root y)
    (reachν : ∀ y ∈ support ν, Relation.ReflTransGen
      (fun x y => x ∈ support ν ∧ y ∈ support ν ∧ y ∈ nbr x) root y)
    (agree : ∀ x ∈ seen, μ x = ν x) (closed : exposed nbr root μ seen ⊆ seen) :
    μ = ν := by
  have hμ := support_subset_of_closed nbr reachμ closed
  have hν := support_subset_of_closed nbr reachν (exposed_congr nbr root agree ▸ closed)
  funext x
  by_cases hx : x ∈ seen
  · exact agree x hx
  · have zero (ρ : A → Fin 3) (hρ : support ρ ⊆ seen) : ρ x = 0 := by
      by_contra hn
      exact hx (hρ (by simp [support, hn]))
    exact (zero μ hμ).trans (zero ν hν).symm

private theorem eq_of_answers [LinearOrder A] (nbr : A → Finset A) {D m : ℕ}
    (hD : ∀ x, (nbr x).card ≤ D) {μ ν : A → Fin 3} (hμ : (support μ).card ≤ m)
    (root : A)
    (reachμ : ∀ y ∈ support μ, Relation.ReflTransGen
      (fun x y => x ∈ support μ ∧ y ∈ support μ ∧ y ∈ nbr x) root y)
    (reachν : ∀ y ∈ support ν, Relation.ReflTransGen
      (fun x y => x ∈ support ν ∧ y ∈ support ν ∧ y ∈ nbr x) root y)
    (fuel : ℕ) (seen : Finset A) (budget : fuel + seen.card = 1 + D * m)
    (inspected : seen ⊆ exposed nbr root μ seen)
    (agree : ∀ x ∈ seen, μ x = ν x)
    (same : answers nbr root μ fuel seen = answers nbr root ν fuel seen) :
    μ = ν := by
  induction fuel generalizing seen with
  | zero =>
    have hc := exposed_card nbr hD hμ root seen
    simp only [Nat.zero_add] at budget
    have hex := Finset.eq_of_subset_of_card_le inspected (budget ▸ hc)
    exact eq_of_closed nbr reachμ reachν agree hex.ge
  | succ fuel ih =>
    have equalPick : pick (exposed nbr root μ seen \ seen) =
        pick (exposed nbr root ν seen \ seen) := by
      rw [exposed_congr nbr root agree]
    cases hp : pick (exposed nbr root μ seen \ seen) with
    | none =>
      exact eq_of_closed nbr reachμ reachν agree
        (Finset.sdiff_eq_empty_iff_subset.mp (empty_of_pick hp))
    | some x =>
      have hx := Finset.mem_sdiff.mp (mem_of_pick hp)
      have hpν := equalPick.symm.trans hp
      simp only [answers, hp, hpν] at same
      have head : μ x = ν x := by
        simpa only [Fin.cases_zero] using congrFun same 0
      have tail : answers nbr root μ fuel (insert x seen) =
          answers nbr root ν fuel (insert x seen) := by
        funext i
        simpa only [Fin.cases_succ] using congrFun same i.succ
      refine ih (insert x seen) ?_ ?_ ?_ tail
      · rw [Finset.card_insert_of_not_mem hx.2]
        omega
      · exact (Finset.insert_subset_iff.mpr ⟨hx.1, inspected⟩).trans
          (exposed_mono nbr root μ (Finset.subset_insert x seen))
      · intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hy
        · exact head
        · exact agree y hy

/-- Rooted sparse labelings inject into a root and a fixed-length word of ternary answers. -/
theorem sparse_card_le (nbr : A → Finset A) (D m : ℕ) (hD : ∀ a, (nbr a).card ≤ D) :
    Nat.card {μ // Sparse nbr m μ} ≤ Fintype.card A * 3^(1 + D * m) := by
  classical
  let order := Fintype.equivFin A
  letI : LinearOrder A := LinearOrder.lift' order order.injective
  let root (μ : {μ // Sparse nbr m μ}) := Classical.choose μ.property.2
  let encode (μ : {μ // Sparse nbr m μ}) :
      A × (Fin (1 + D * m) → Fin 3) :=
    (root μ, answers nbr (root μ) μ.val (1 + D * m) ∅)
  have inj : Function.Injective encode := by
    intro μ ν h
    have hr : root μ = root ν := congrArg Prod.fst h
    have hs : answers nbr (root μ) μ.val (1 + D * m) ∅ =
        answers nbr (root μ) ν.val (1 + D * m) ∅ :=
      (congrArg Prod.snd h).trans
        (congrArg (fun r => answers nbr r ν.val (1 + D * m) ∅) hr.symm)
    apply Subtype.ext
    apply eq_of_answers nbr hD μ.property.1 (root μ)
      (Classical.choose_spec μ.property.2).2 (hr.symm ▸ (Classical.choose_spec ν.property.2).2)
      (1 + D * m) ∅ (by simp) (Finset.empty_subset _) _ hs
    simp
  calc
    _ ≤ Nat.card (A × (Fin (1 + D * m) → Fin 3)) := Nat.card_le_card_of_injective encode inj
    _ = _ := by rw [Nat.card_prod, Nat.card_fun]; simp only [Nat.card_eq_fintype_card, Fintype.card_fin]

end Andreev.Marked

#print axioms Andreev.Marked.sparse_card_le
