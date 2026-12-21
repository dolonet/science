import PacketNodes
import OrbitSelect
import TakeSubset
import ImageRows
import RoutePredicate

namespace Andreev.Bit

open Andreev.Subfield Finset

section Completion

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {K : I → Type} [∀ i, Fintype (K i)] {k : ∀ i, Numbering (K i)}
  {S P : ∀ i, Finset (K i)} {m : I → ℕ}

/-- Extend a timed seed set to the prescribed size inside a timed pool. -/
theorem TestTime.completeSubset (seed : TestTime x k (fun i z => z ∈ S i))
    (pool : TestTime x k (fun i z => z ∈ P i)) (size : SizeTime x k)
    (seedSize : WordTime x (fun i => marks (S i).card))
    (count : WordTime x (fun i => marks (m i)))
    (inside : ∀ i, S i ⊆ P i) (enough : ∀ i, (S i).card ≤ m i)
    (room : ∀ i, m i ≤ (P i).card) :
    ∃ U : ∀ i, Finset (K i), TestTime x k (fun i z => z ∈ U i) ∧
      (∀ i, S i ⊆ U i) ∧ (∀ i, U i ⊆ P i) ∧ ∀ i, (U i).card = m i := by
  classical
  have available : TestTime x k (fun i z => z ∈ P i \ S i) := by
    refine TestTime.build _ size ?_
    intro J B _ y s z env arg
    simpa only [mem_sdiff] using
      ((pool.pull s env).apply arg).truthAnd ((seed.pull s env).apply arg).truthNot
  have capacity (i : I) : m i - (S i).card ≤ (P i \ S i).card := by
    rw [card_sdiff (inside i)]
    exact Nat.sub_le_sub_right (room i) _
  obtain ⟨Z, hz, sub, card⟩ := available.takeSubset size (count.sub seedSize) capacity
  refine ⟨fun i => S i ∪ Z i, ?_, fun i => subset_union_left _ _, ?_, ?_⟩
  · refine TestTime.build _ size ?_
    intro J B _ y s z env arg
    simpa only [mem_union] using
      ((seed.pull s env).apply arg).truthOr ((hz.pull s env).apply arg)
  · intro i
    exact union_subset (inside i) ((sub i).trans (sdiff_subset _ _))
  · intro i
    rw [card_union_of_disjoint (disjoint_sdiff.mono_right (sub i)), card,
      Nat.add_sub_of_le (enough i)]

end Completion

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {F K V : I → Type} [∀ i, Field (F i)] [∀ i, Field (K i)]
  [∀ i, Algebra (F i) (K i)] [∀ i, Fintype (F i)] [∀ i, Fintype (K i)]
  {f : ∀ i, Numbering (F i)} {k : ∀ i, Numbering (K i)}
  {r : I → ℕ} {q : ∀ i, Extension (F i) (K i) (r i)}
  [∀ i, Fintype (V i)] {v : ∀ i, Numbering (V i)} {a : ∀ i, Sites (q i) (V i)}

/-- Select a timed front of fixed elements containing all prescribed sites. -/
theorem ExtensionTime.front (h : ExtensionTime x f k q)
    (sz : SizeTime x v) (site : MapTime x v k (fun i => (a i).x)) :
    ∃ g : ∀ i, Front (a i), TestTime x k (fun i z => z ∈ (g i).A) := by
  classical
  let S (i : I) : Finset (K i) := univ.map ⟨(a i).x, (a i).inj⟩
  let P (i : I) : Finset (K i) :=
    univ.map ⟨algebraMap (F i) (K i), (algebraMap (F i) (K i)).injective⟩
  have seed : TestTime x k (fun i z => z ∈ S i) := by
    simpa only [S, map_eq_image, Function.Embedding.coeFn_mk] using
      site.imageSet sz h.ext.size
  have pool : TestTime x k (fun i z => z ∈ P i) := by
    simpa only [P, map_eq_image, Function.Embedding.coeFn_mk] using
      h.emb.imageSet h.base.size h.ext.size
  have seedCard (i : I) : (S i).card = Fintype.card (V i) := by simp [S]
  have poolCard (i : I) : (P i).card = Fintype.card (F i) := by simp [P]
  have fixed (i : I) (z : K i) : z ∈ P i ↔ (q i).σ z = z := by
    rw [(q i).fixed]
    simp [P]
  have cover (i : I) (j : V i) : (a i).x j ∈ S i :=
    mem_map.mpr ⟨j, mem_univ j, rfl⟩
  have inside (i : I) : S i ⊆ P i := by
    intro z hz
    obtain ⟨j, _, rfl⟩ := mem_map.mp hz
    exact (fixed i _).mpr ((a i).fix j)
  have enough (i : I) : (S i).card ≤ r i * Fintype.card (V i) ^ 2 := by
    rw [seedCard, pow_two]
    have hn : 0 < Fintype.card (V i) := (a i).pos
    have hr : 0 < r i := Nat.lt_of_lt_of_le (by decide) (q i).length
    exact (Nat.le_mul_of_pos_right _ hn).trans (Nat.le_mul_of_pos_left _ hr)
  have count : WordTime x (fun i => marks (r i * Fintype.card (V i) ^ 2)) := by
    simpa only [pow_two] using h.length.mul (sz.order.mul sz.order)
  obtain ⟨U, time, contains, sub, size⟩ :=
    seed.completeSubset pool h.ext.size (by simpa only [seedCard] using sz.order)
      count inside enough (fun i => by rw [poolCard]; exact (a i).fit)
  exact ⟨fun i => ⟨U i, fun j => contains i (cover i j),
    fun z hz => (fixed i z).mp (sub i hz), size i⟩, time⟩

#print axioms TestTime.completeSubset
#print axioms ExtensionTime.front

end Andreev.Bit
