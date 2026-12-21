import ScoreTime
import ExactScore
import TakeSubset

open scoped BigOperators

namespace Andreev.Bit

open Andreev.ExactRoute
open Andreev.Word.Rounded (columns mem_columns)

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {V : I → Type} [∀ i, DecidableEq (V i)] [∀ i, Fintype (V i)]
  {e : ∀ i, Numbering (V i)} {R : ∀ i, V i → Finset (V i)} {a t : ∀ i, V i}

private theorem orderCube (n : SizeTime x e) :
    WordTime x (fun i => marks (Fintype.card (V i) ^ 3)) := by
  simpa only [pow_succ, pow_zero, one_mul] using (n.order.mul n.order).mul n.order

private theorem exactScoreTime (h : TestTime x (fun i => (e i).prod (e i))
    (fun i p => p.2 ∈ R i p.1)) (n : SizeTime x e)
    (ha : ValueTime x e a) (ht : ValueTime x e t) :
    WordTime x (fun i => marks (score (R i) (a i) (t i))) := by
  refine (n.sumNat (fun i b => if t i ∈ R i b then
    Fintype.card (V i) ^ 3 / (R i (a i) ∩ R i b).card else 0) ?_).congr (fun _ => rfl) ?_
  · intro J B _ y s b env val
    have sz := n.pull s env
    have table := h.pull s env
    have d := table.interCard sz (ha.pull s env) val
    have hit := table.apply (val.pair (ht.pull s env) sz)
    refine (hit.cond ((orderCube sz).div d) (WordTime.fixed y (marks 0))).congr (fun _ => rfl) ?_
    intro j
    by_cases hj : t (s j) ∈ R (s j) (b j) <;> simp [hj]
  · intro i
    simp [score, columns, Finset.sum_filter]

private theorem exactLightRows (h : TestTime x (fun i => (e i).prod (e i))
    (fun i p => p.2 ∈ R i p.1)) (n : SizeTime x e) (ht : ValueTime x e t) :
    TestTime x e (fun i a => a ∈ lightColumn (R i) (t i)) := by
  refine TestTime.build _ n ?_
  intro J B _ y s a env ha
  have sz := n.pull s env
  have table := h.pull s env
  have val := ht.pull s env
  have hit := table.apply (ha.pair val sz)
  have total := (exactScoreTime table sz ha val).add sz.order
  have bound := total.le ((WordTime.fixed y (marks 6)).mul (orderCube sz))
  refine (hit.truthAnd bound.ofDecide).congr (fun _ => rfl) ?_
  intro j
  simp only [lightColumn, Finset.mem_filter, mem_columns]

/-- Find a light set with exactly the target number of starting points. -/
theorem TestTime.selectSix [∀ i, Nonempty (V i)]
    (h : TestTime x (fun i => (e i).prod (e i)) (fun i p => p.2 ∈ R i p.1))
    (n : SizeTime x e) (hd : ∀ i, Fintype.card (V i) ^ 2 < 3 * ∑ a, (R i a).card) :
    ∃ S : ∀ i, Finset (V i), TestTime x e (fun i a => a ∈ S i) ∧
      ∀ i, (S i).card = (Fintype.card (V i) + 5) / 6 ∧ Light (R i) (S i) := by
  let ok (i : I) (t : V i) := Fintype.card (V i) ≤ 6 * (lightColumn (R i) t).card
  have test : TestTime x e ok := by
    refine TestTime.build _ n ?_
    intro J B _ y s t env val
    have sz := n.pull s env
    have count := (exactLightRows (h.pull s env) sz val).cardSet sz
    exact (sz.order.le ((WordTime.fixed y (marks 6)).mul count)).ofDecide
  have ex (i : I) : ∃ t, ok i t := large_column (R i) (hd i)
  let t (i : I) := (e i).first (ok i) (ex i)
  have rows := exactLightRows h n (test.first n ex)
  have room (i : I) : (Fintype.card (V i) + 5) / 6 ≤ (lightColumn (R i) (t i)).card := by
    have bound : Fintype.card (V i) ≤ 6 * (lightColumn (R i) (t i)).card :=
      (e i).first_spec (ok i) (ex i)
    omega
  have count := (n.order.add (WordTime.fixed x (marks 5))).div (WordTime.fixed x (marks 6))
  obtain ⟨S, time, sub, card⟩ := rows.takeSubset n count room
  refine ⟨S, time, fun i => ⟨card i, ?_⟩⟩
  have light := lightColumn_light (R i) (t i)
  refine ⟨fun a ha b hb => light.1 a (sub i ha) b (sub i hb), fun a ha => ?_⟩
  exact (Finset.sum_le_sum_of_subset_of_nonneg (sub i) (fun _ _ _ => by positivity)).trans
    (light.2 a (sub i ha))

end Andreev.Bit

#print axioms Andreev.Bit.TestTime.selectSix
