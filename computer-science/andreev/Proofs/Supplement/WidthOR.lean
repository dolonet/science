import ReadableTable

namespace Andreev.ListWidth

open Andreev.Projection

/-- OR accepts every Boolean word except the all-false word. -/
def orWord {n : ℕ} (x : Fin n → Bool) : Prop := x ≠ fun _ => false

theorem or_card {n : ℕ} [Fintype {x : Fin n → Bool // orWord x}] :
    Fintype.card {x : Fin n → Bool // orWord x} = 2^n - 1 := by
  classical
  simpa only [Fintype.card_subtype_eq, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    using @Fintype.card_subtype_compl (Fin n → Bool) inferInstance
      (fun x => x = fun _ => false) inferInstance ‹Fintype {x // orWord x}›

theorem or_pos {n : ℕ} (hn : 1 ≤ n) : Nonempty {x : Fin n → Bool // orWord x} := by
  refine ⟨⟨fun _ => true, ?_⟩⟩
  intro h
  exact Bool.noConfusion (congrFun h (⟨0, hn⟩ : Fin n))

theorem or_table_card {K : Type} [Field K] {k n : ℕ}
    (t : Andreev.Network.ReadableTable K k (@orWord n))
    [Fintype {f : BoundedPolynomial K k // ∀ x, t.matrix x (f.val.eval x) = true}] :
    Fintype.card {f : BoundedPolynomial K k // ∀ x, t.matrix x (f.val.eval x) = true} =
      2^n - 1 := by
  letI : Fintype {x : Fin n → Bool // orWord x} := Fintype.ofFinite _
  exact (Fintype.card_congr t.equiv).trans or_card

theorem or_table_pos {K : Type} [Field K] {k n : ℕ}
    (t : Andreev.Network.ReadableTable K k (@orWord n)) (hn : 1 ≤ n) :
    Nonempty {f : BoundedPolynomial K k // ∀ x, t.matrix x (f.val.eval x) = true} :=
  (or_pos hn).map t.equiv.symm

#print axioms Andreev.ListWidth.or_card
#print axioms Andreev.ListWidth.or_pos
#print axioms Andreev.ListWidth.or_table_card
#print axioms Andreev.ListWidth.or_table_pos

end Andreev.ListWidth
