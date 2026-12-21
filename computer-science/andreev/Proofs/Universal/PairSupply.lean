import TwoGeometry
import ArmSets

namespace Andreev.Two

open Andreev.Bit Finset

variable {F K V : Type} [Field F] [Field K] [Fintype F] [Fintype K] [Algebra F K]

theorem SquareField.supply [DecidableEq K] [Fintype V]
    (q : SquareField F K) (r : V → Reflection F) (e : Numbering V)
    (room : 2 * Fintype.card V + 2 ≤ Fintype.card F) (j : Fin e.size) (t : V → K) :
    ∃ z, z ∈ q.pool (r (e.elem j)) ∧ ∀ a : V, (e.rank a).val < j.val →
      z ≠ t a ∧ z ≠ q.σ (t a) := by
  let endpoint (p : Fin j.val × Bool) : K :=
    let x := t (e.elem ⟨p.1.val, p.1.isLt.trans j.isLt⟩)
    if p.2 then q.σ x else x
  let used := univ.image endpoint
  have used_card : used.card ≤ j.val * 2 := by
    calc
      used.card ≤ (univ : Finset (Fin j.val × Bool)).card := card_image_le
      _ = j.val * 2 := by simp
  have pool_room := q.pool_card (r (e.elem j))
  have rank_bound : j.val < Fintype.card V := e.size_card ▸ j.isLt
  have available : used.card < (q.pool (r (e.elem j))).card := by omega
  obtain ⟨z, hz, fresh⟩ : ∃ z ∈ q.pool (r (e.elem j)), z ∉ used := by
    by_contra! h
    exact (not_le_of_gt available) (card_le_card h)
  refine ⟨z, hz, fun a ha => ?_⟩
  let i : Fin j.val := ⟨(e.rank a).val, ha⟩
  have idx : (⟨i.val, i.isLt.trans j.isLt⟩ : Fin e.size) = e.rank a := Fin.ext rfl
  have elem : e.elem ⟨i.val, i.isLt.trans j.isLt⟩ = a := by
    rw [idx, Numbering.rank, e.elem.apply_symm_apply]
  constructor
  · intro h
    apply fresh
    exact mem_image.mpr ⟨(i, false), mem_univ _, by simpa [endpoint, elem] using h.symm⟩
  · intro h
    apply fresh
    exact mem_image.mpr ⟨(i, true), mem_univ _, by simpa [endpoint, elem] using h.symm⟩

theorem SquareField.ordered_distinct
    (q : SquareField F K) (e : Numbering V) (t : V → K)
    (hm : ∀ a, q.σ (t a) ≠ t a)
    (hf : ∀ a b, (e.rank a).val < (e.rank b).val → t b ≠ t a ∧ t b ≠ q.σ (t a)) :
    Function.Injective (fun p : V × Bool => if p.2 then q.σ (t p.1) else t p.1) := by
  let endpoint (a : V) (i : Bool) : K := if i then q.σ (t a) else t a
  have cross {a b : V} (hab : (e.rank a).val < (e.rank b).val) (i k : Bool) :
      endpoint b k ≠ endpoint a i := by
    obtain ⟨hne, hpartner⟩ := hf a b hab
    cases i <;> cases k <;> simp only [endpoint, Bool.false_eq_true, if_false, if_true]
    · exact hne
    · intro h
      exact hpartner (by simpa only [q.invol] using congrArg q.σ h)
    · exact hpartner
    · exact fun h => hne (q.σ.injective h)
  rintro ⟨a, i⟩ ⟨b, k⟩ h
  change endpoint a i = endpoint b k at h
  rcases lt_trichotomy (e.rank a).val (e.rank b).val with hab | hab | hab
  · exact (cross hab i k h.symm).elim
  · have eq : a = b := e.elem.symm.injective (Fin.ext hab)
    subst b
    cases i <;> cases k
    · rfl
    · exact (hm a h.symm).elim
    · exact (hm a h).elim
    · rfl
  · exact (cross hab k i h).elim

#print axioms Andreev.Two.SquareField.supply
#print axioms Andreev.Two.SquareField.ordered_distinct

end Andreev.Two
