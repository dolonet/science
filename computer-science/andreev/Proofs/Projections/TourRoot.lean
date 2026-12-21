import Tours

namespace Andreev.Cuts

open DG285.HCProjection Function
open scoped Classical

variable {V : Type} [Fintype V]

theorem tour_root {root : V} (t : Tours root) (a : V) : CyclicOrder t.val a := by
  obtain ⟨order, horbit⟩ := t.property.1
  obtain ⟨i, hi⟩ := order.surjective a
  obtain ⟨hreturn, hfirst⟩ := (cyclicOrder_iff_firstReturn t.val root).mp t.property
  have shift (n : ℕ) :
      (t.val : V → V)^[n] a = (t.val : V → V)^[i.val] ((t.val : V → V)^[n] root) := by
    rw [← hi, horbit, ← iterate_add_apply, Nat.add_comm, iterate_add_apply]
  apply (cyclicOrder_iff_firstReturn t.val a).mpr
  constructor
  · rw [shift, hreturn, ← horbit, hi]
  · intro n hn hcard heq
    apply hfirst n hn hcard
    apply t.val.injective.iterate i.val
    rw [← shift, heq, ← horbit, hi]

theorem tour_equal {root : V} (t u : Tours root) (a : V)
    (same : ∀ i : Fin (Fintype.card V),
      (t.val : V → V)^[i.val] a = (u.val : V → V)^[i.val] a) : t = u := by
  obtain ⟨⟨order, horbit⟩, ht⟩ := tour_root t a
  have hu := (tour_root u a).2
  apply Subtype.ext
  apply Equiv.ext
  intro b
  obtain ⟨i, rfl⟩ := order.surjective b
  rw [horbit]
  change (t.val : V → V) ((t.val : V → V)^[i.val] a) =
    (u.val : V → V) ((t.val : V → V)^[i.val] a)
  conv_rhs => rw [same i]
  rw [← iterate_succ_apply' (f := (t.val : V → V)),
    ← iterate_succ_apply' (f := (u.val : V → V))]
  by_cases hn : i.val + 1 < Fintype.card V
  · exact same ⟨i.val + 1, hn⟩
  · have hlast : i.val + 1 = Fintype.card V := by omega
    rw [Nat.succ_eq_add_one, hlast, ht, hu]

#print axioms Andreev.Cuts.tour_root
#print axioms Andreev.Cuts.tour_equal

end Andreev.Cuts
