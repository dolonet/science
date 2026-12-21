import NearValues

namespace Andreev.NearTable.Layout

open Andreev.Projection

variable {K : Type} [Field K] [Fintype K] {n : ℕ} (l : Layout K n)
  {p : (Fin n → Bool) → Prop}

theorem passes {x : Fin n → Bool} (hx : p x) (z : K) :
    l.Allowed p z (l.fill x (l.code x) z) := by
  refine ⟨?_,?_,l.fill_outside x _ z⟩
  · rintro i rfl
    rw [l.fill_bit]
    cases x i <;> simp [symbol]
  · rintro rfl
    exact ⟨x,hx,l.fill_extra _ _⟩

theorem recover [CharP K 2] (y : K → K) (ok : ∀ z, l.Allowed p z (y z))
    (zero : ∑ z, y z = 0) :
    ∃ x, p x ∧ y = l.fill x (l.code x) := by
  have bits (i : Fin n) : ∃ b, y (l.addr i) = l.symbol i b := by
    rcases (l.at_bit p i _).mp (ok _) with h|h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  choose x hx using bits
  have h : y = l.fill x (y l.extra) := by
    funext z
    by_cases hz : z = l.extra
    · subst z
      exact (l.fill_extra _ _).symm
    by_cases he : ∃ i, l.addr i = z
    · obtain ⟨i,rfl⟩ := he
      rw [l.fill_bit,hx]
    push_neg at he
    exact ((ok z).2.2 hz he).trans (l.fill_outside x _ z hz he).symm
  have val := (l.sum_zero x (y l.extra)).mp (by rwa [← h])
  obtain ⟨b,hb,eq⟩ := (ok _).2.1 rfl
  have bx := l.code_injective (eq.symm.trans val)
  subst b
  exact ⟨x,hb,h.trans (by rw [val])⟩

abbrev Poly (K : Type) [Field K] [Fintype K] :=
  BoundedPolynomial K (Fintype.card K - 2)

theorem eval_sum (f : Poly K) : ∑ z, f.val.eval z = 0 := by
  refine (sum_rule _).mpr ⟨f,fun _ => rfl,?_⟩
  intro g h
  have hq : 1 < Fintype.card K := Fintype.one_lt_card
  exact boundedPolynomial_eval_injective _ (by omega) (funext h)

theorem unique_word [CharP K 2] {f : Poly K} (ok : ∀ z, l.Allowed p z (f.val.eval z)) :
    ∃! x, p x ∧ f.val.eval = l.fill x (l.code x) := by
  obtain ⟨x,hx,eq⟩ := l.recover _ ok (eval_sum f)
  refine ⟨x,⟨hx,eq⟩,?_⟩
  rintro b ⟨_,hb⟩
  apply l.code_injective
  simpa only [l.fill_extra] using congrFun (hb.symm.trans eq) l.extra

#print axioms Andreev.NearTable.Layout.passes
#print axioms Andreev.NearTable.Layout.recover
#print axioms Andreev.NearTable.Layout.eval_sum
#print axioms Andreev.NearTable.Layout.unique_word

end Andreev.NearTable.Layout
