import WideReady
import WideMaps
import WideMatrix

namespace Andreev.Bit.WideFamily

open Andreev.Network DG285.Membership.FieldInput

variable {u : UniversalFamily} {I : Type*} {A : Type}

/-- The initial word fixes the table before the program is selected.
Every setting uses that table and its two maps. -/
structure Cost (x : I → List A) (s : I → WideFamily u) (w : ∀ i, (s i).Table) : Prop where
  build : OrderTime (fun i => Q (s i).f) x (fun i => (s i).setup.output (w i))
  matrix : OrderTime (fun z => Q (s z.1).f)
    (fun z : (i : I) × (s i).Program => wordPair (x z.1) (List.ofFn z.2))
    (fun z => List.ofFn (entries (index (s z.1).f (s z.1).monic) ((w z.1).programmed z.2)))
  forward : OrderTime (fun z => Q (s z.1).f)
    (fun z : Accept s => encodeWord x z)
    (fun z => bitTape (index (s z.1).f (s z.1).monic)
      (forwardPoly ((w z.1).programmed z.2.1) z.2.2))
  inverse : OrderTime (fun z => Q (s z.1).f)
    (fun z : Fit s w => decodeWord x z)
    (fun z => List.ofFn (((w z.1).programmed z.2.1).equiv z.2.2).val)

theorem cost [Fintype A] {x : I → List A} {s : I → WideFamily u}
    {w : ∀ i, (s i).Table}
    (env : WordTime x (fun i => (s i).word))
    (len : ∀ i, (x i).length ≤ 22 * (Q (s i).f)^2)
    (h : WideInput.Timed x (fun i => (s i).setup) w) : Cost x s w := by
  have base := env.trans ((setup_time u).reindex s)
  refine ⟨(h.cost base len).table, ?_, ?_, ?_⟩
  · exact (matrix_time env base h).orderTime 23 (fun z => setting_length len z.1 z.2)
  · exact (forward_time (s := s) h).orderTime 23 (encode_length len)
  · exact (inverse_time env base h).orderTime 24 (decode_length len)

theorem point_cost (s : I → WideFamily u) (room : ∀ i,
    (u.constant : ℝ) * ((((s i).size.val : ℝ) + 2) * Real.logb 2 (((s i).size.val : ℝ) + 2))
      ≤ pointBound (Q (s i).f) (s i).k) :
    ∃ (U : ∀ i, Finset (AdjoinRoot (s i).f)) (w : ∀ i, (s i).Table),
      Cost (fun i => (s i).supplied (U i)) s w := by
  obtain ⟨U,w,t⟩ := advised s (fun i => point (room i))
  exact ⟨U,w,cost (supplied_time s U) (fun i => (s i).supplied_length _) t⟩

theorem built_cost (s : I → WideFamily u)
    (h : WideInput.Built (fun i => (s i).setup)) :
    ∃ w : ∀ i, (s i).Table, Cost (fun i => (s i).word) s w := by
  obtain ⟨w,t,_⟩ := h.solve
  exact ⟨w,cost (WordTime.self _) (fun i => (s i).length) (t.input ((setup_time u).reindex s))⟩

#print axioms Cost
#print axioms cost
#print axioms point_cost
#print axioms built_cost

end Andreev.Bit.WideFamily
