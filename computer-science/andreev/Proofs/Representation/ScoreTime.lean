import InterCard
import Rounded

open scoped BigOperators

namespace Andreev.Bit

open Andreev.Word Andreev.Word.Rounded

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {V : I → Type} [∀ i, DecidableEq (V i)] [∀ i, Fintype (V i)]
  {e : ∀ i, Numbering (V i)} {R : ∀ i, V i → Finset (V i)} {a t : ∀ i, V i}

theorem SizeTime.order (n : SizeTime x e) : WordTime x (fun i => marks (Fintype.card (V i))) :=
  WordTime.congr n (fun _ => rfl) (fun i => congrArg marks (e i).size_card)

theorem TestTime.scoreTime (h : TestTime x (fun i => (e i).prod (e i))
    (fun i p => p.2 ∈ R i p.1)) (n : SizeTime x e)
    (ha : ValueTime x e a) (ht : ValueTime x e t) :
    WordTime x (fun i => marks (score (R i) (a i) (t i))) := by
  refine (n.sumNat (fun i b => if t i ∈ R i b then
    Fintype.card (V i) / (R i (a i) ∩ R i b).card else 0) ?_).congr (fun _ => rfl) ?_
  · intro J B _ y s b env val
    have sz := n.pull s env
    have table := h.pull s env
    have d := table.interCard sz (ha.pull s env) val
    have hit := table.apply (val.pair (ht.pull s env) sz)
    refine (hit.cond (sz.order.div d) (WordTime.fixed y (marks 0))).congr (fun _ => rfl) ?_
    intro j
    by_cases hj : t (s j) ∈ R (s j) (b j) <;> simp [hj]
  · intro i
    simp [score, columns, Finset.sum_filter]

theorem TestTime.lightRows (h : TestTime x (fun i => (e i).prod (e i))
    (fun i p => p.2 ∈ R i p.1)) (n : SizeTime x e) (ht : ValueTime x e t) :
    TestTime x e (fun i a => a ∈ lightColumn (R i) (t i)) := by
  refine TestTime.build _ n ?_
  intro J B _ y s a env ha
  have sz := n.pull s env
  have table := h.pull s env
  have val := ht.pull s env
  have hit := table.apply (ha.pair val sz)
  have bound := (table.scoreTime sz ha val).le ((WordTime.fixed y (marks 7)).mul sz.order)
  refine (hit.truthAnd bound.ofDecide).congr (fun _ => rfl) ?_
  intro j
  simp only [lightColumn, Finset.mem_filter, mem_columns]

theorem TestTime.selectLight [∀ i, Nonempty (V i)]
    (h : TestTime x (fun i => (e i).prod (e i)) (fun i p => p.2 ∈ R i p.1))
    (n : SizeTime x e) (hd : ∀ i, 2 * Fintype.card (V i) ^ 2 ≤ 7 * ∑ a, (R i a).card) :
    ∃ S : ∀ i, Finset (V i), TestTime x e (fun i a => a ∈ S i) ∧
      ∀ i, Fintype.card (V i) ≤ 8 * (S i).card ∧ Light (R i) (S i) := by
  let ok (i : I) (t : V i) := Fintype.card (V i) ≤ 8 * (lightColumn (R i) t).card
  have test : TestTime x e ok := by
    refine TestTime.build _ n ?_
    intro J B _ y s t env val
    have sz := n.pull s env
    have count := ((h.pull s env).lightRows sz val).cardSet sz
    exact (sz.order.le ((WordTime.fixed y (marks 8)).mul count)).ofDecide
  have ex (i : I) : ∃ t, ok i t := rounded_light_column (R i) (hd i)
  exact ⟨_,h.lightRows n (test.first n ex),fun i =>
    ⟨(e i).first_spec (ok i) (ex i),lightColumn_light _ _⟩⟩

#print axioms SizeTime.order
#print axioms TestTime.scoreTime
#print axioms TestTime.lightRows
#print axioms TestTime.selectLight

end Andreev.Bit
