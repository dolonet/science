import MeetOrder
import Balance

namespace Andreev.Bit

open scoped BigOperators

variable {V : Type} [DecidableEq V]
variable {R : V → Finset V} {S : Finset V} {k : V × V → ℕ}

theorem freeMeet_exists (h : Andreev.Word.Light R S)
    (order : ∀ a b : V × V, k a < k b →
      (R a.1 ∩ R a.2).card ≤ (R b.1 ∩ R b.2).card)
    (m : V × V → V) (p : V × V) (ha : p.1 ∈ S) (hb : p.2 ∈ S) :
    ∃ t, freeMeet R S k m p t := by
  let d (q : V × V) := (R q.1 ∩ R q.2).card
  have earlier (e : V → V × V) (a : V) (ha' : a ∈ S) (he : e a = p)
      (hpos : ∀ z ∈ S, 0 < d (e z))
      (hs : ∑ z ∈ S, (↑(d (e z)) : ℝ)⁻¹ ≤ 8) :
      (S.filter fun z => k (e z) < k p).card < 8 * d p := by
    refine Andreev.Word.earlier_card_lt S _ a (fun z => d (e z)) (d p) ?_ ?_ ?_ hs
    · intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact ha'
      · exact (Finset.mem_filter.mp hz).1
    · simp [he]
    · intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact ⟨hpos z ha', le_of_eq (congrArg d he)⟩
      · obtain ⟨hzS, hzlt⟩ := Finset.mem_filter.mp hz
        exact ⟨hpos z hzS, order (e z) p hzlt⟩
  have hrow := earlier (fun z => (p.1, z)) p.2 hb (Prod.eta p)
    (fun z hz => h.1 p.1 ha z hz) (h.2 p.1 ha)
  have hcol := earlier (fun z => (z, p.2)) p.1 ha (Prod.eta p)
    (fun z hz => h.1 z hz p.2 hb) (by
      simpa only [d, Finset.inter_comm (R p.2)] using h.2 p.2 hb)
  simpa only [freeMeet, Andreev.Word.fiber, Finset.filter_filter, d] using
    Andreev.Word.choose_meet (R p.1 ∩ R p.2) _ _
      (fun z => m (p.1, z)) (fun z => m (z, p.2)) hrow hcol

-- The final edge of a given color has all other edges of that color before it.
private theorem fiber_card_le (e : V → V × V) (key : Function.Injective fun z => k (e z))
    (f : V → V) (u : V)
    (cap : ∀ a ∈ S, (S.filter fun z => k (e z) < k (e a) ∧ f z = f a).card < 16) :
    (S.filter fun z => f z = u).card ≤ 16 := by
  let B := S.filter fun z => f z = u
  change B.card ≤ 16
  by_cases hn : B.Nonempty
  · obtain ⟨a, ha, hmax⟩ := B.exists_max_image (fun z => k (e z)) hn
    obtain ⟨haS, hau⟩ := Finset.mem_filter.mp ha
    let T := S.filter fun z => k (e z) < k (e a) ∧ f z = f a
    have hsub : B ⊆ insert a T := by
      intro z hz
      by_cases hza : z = a
      · exact Finset.mem_insert.mpr (Or.inl hza)
      · obtain ⟨hzS, hzu⟩ := Finset.mem_filter.mp hz
        have hlt : k (e z) < k (e a) :=
          lt_of_le_of_ne (hmax z hz) (fun h => hza (key h))
        exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr
          ⟨hzS, hlt, hzu.trans hau.symm⟩))
    have haT : a ∉ T := by simp [T]
    have hc := Finset.card_le_card hsub
    rw [Finset.card_insert_of_not_mem haT] at hc
    have hcap : T.card < 16 := cap a haS
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.card_empty]
    exact Nat.zero_le _

theorem balanced_of_freeMeet {m : V × V → V} (inj : Function.Injective k)
    (hm : ∀ p : V × V, p.1 ∈ S → p.2 ∈ S → freeMeet R S k m p (m p)) :
    Andreev.Word.Balanced R S (fun x y => m (x, y)) := by
  refine ⟨fun x hx y hy => (hm (x, y) hx hy).1, ?_, ?_⟩
  · intro x hx t
    exact fiber_card_le (fun z => (x, z))
      (fun _ _ h => congrArg Prod.snd (inj h)) (fun z => m (x, z)) t
      (fun y hy => (hm (x, y) hx hy).2.1)
  · intro y hy t
    exact fiber_card_le (fun z => (z, y))
      (fun _ _ h => congrArg Prod.fst (inj h)) (fun z => m (z, y)) t
      (fun x hx => (hm (x, y) hx hy).2.2)

#print axioms freeMeet_exists
#print axioms balanced_of_freeMeet

end Andreev.Bit
