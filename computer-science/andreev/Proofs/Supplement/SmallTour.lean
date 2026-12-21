import TourLabels
import ComparatorGate
import FrameDigits
import SimpleWeights

namespace Andreev.Pictures

open Andreev.Direct Andreev.Cuts Andreev.Bit DG29.TraceControls

private def addresses : Fin 3 → Position 2 := ![3, 1, 0]

/-- At time zero the address bits are numbered from the least significant bit.
Thus the paper's addresses 11, 01, 00 are 3, 1, 0 here. -/
def threeCityRoute : Route 2 3 where
  path := ⟨addresses, by
    change ∀ i j : Fin 3, addresses i = addresses j → i = j
    decide⟩
  step := by
    intro i j step
    fin_cases i <;> fin_cases j <;> try contradiction
    all_goals
      intro k l hl
      fin_cases k <;> fin_cases l <;> first | contradiction | rfl

/-- Lean numbers cities from zero. The first row uses the successor labels
for cities and reserves zero for padding. -/
def threeCityOrder : Fin 3 → Fin 3 := ![0, 2, 1]

private theorem threeCityOrder_bijective : Function.Bijective threeCityOrder := by
  constructor
  · change ∀ i j : Fin 3, threeCityOrder i = threeCityOrder j → i = j
    decide
  · change ∀ j : Fin 3, ∃ i : Fin 3, threeCityOrder i = j
    decide

theorem three_city_example {F B : Type} [Field F] [CharP F 2] [Field B]
    (e : Fin 4 ↪ F) :
    ∃ t : Tours (0 : Fin 3),
      (visitOrder t : Fin 3 → Fin 3) = threeCityOrder ∧
      let p := threeCityRoute
      let hd : 0 < (2 : ℕ) := by decide
      let f := tourArray e hd p t
      tourPass e 0 hd p f ∧
      List.ofFn (fun j => (p.path j).val) = [3, 1, 0] ∧
      List.ofFn (cityWord p.path (visitOrder t)) = [2, 3, 0, 1] ∧
      List.ofFn (fun i : Position 2 => f (0, i, false)) = [e 2, e 3, e 0, e 1] ∧
      ((tourRead hd p (firstSite p 0)).map f).sum = e 3 ∧
      ((tourRead hd p (firstSite p 1)).map f).sum = e 2 ∧
      tourRead hd p (firstSite p 2) = [] ∧
      (∏ u, simpleWeight B (edgeLabel e 0 p u (f u) (((tourRead hd p u).map f).sum))) =
        MvPolynomial.X ((0, 2) : Fin 3 × Fin 3) *
          MvPolynomial.X ((2, 1) : Fin 3 × Fin 3) * MvPolynomial.X ((1, 0) : Fin 3 × Fin 3) := by
  classical
  have starts : begins (0 : Fin 3) threeCityOrder := by
    intro i hi
    have eq : i = 0 := Fin.ext hi
    subst i
    rfl
  obtain ⟨t, horder, _⟩ :=
    (visit_recovery (0 : Fin 3) threeCityOrder).mp ⟨starts, threeCityOrder_bijective⟩
  let p := threeCityRoute
  let hd : 0 < (2 : ℕ) := by decide
  let f := tourArray e hd p t
  have start : rowAt f 0 = initialPacket e (cityWord p.path (visitOrder t)) := rfl
  obtain ⟨a, ha⟩ := tour_arrays e (0 : Fin 3) hd (by decide : 3 ≤ 2^2) p
  have pass : tourPass e 0 hd p f := by
    rw [show f = (a t).val from (ha t).symm]
    exact (a t).property
  have pad : ¬∃ j, p.path j = (2 : Position 2) := by
    change ¬∃ j : Fin 3, addresses j = 2
    decide
  have words : List.ofFn (cityWord p.path (visitOrder t)) = [2, 3, 0, 1] := by
    rw [← horder]
    have w0 := city_at p.path threeCityOrder (2 : Fin 3)
    have w1 := city_at p.path threeCityOrder (1 : Fin 3)
    have w3 := city_at p.path threeCityOrder (0 : Fin 3)
    change cityWord p.path threeCityOrder 0 = 2 at w0
    change cityWord p.path threeCityOrder 1 = 3 at w1
    change cityWord p.path threeCityOrder 3 = 1 at w3
    have w2 := city_off _ threeCityOrder _ pad
    change [cityWord p.path threeCityOrder 0, cityWord p.path threeCityOrder 1,
      cityWord p.path threeCityOrder 2, cityWord p.path threeCityOrder 3] = _
    rw [w0, w1, w2, w3]
  have atRow (i : Position 2) : f (0, i, false) = e (cityWord p.path (visitOrder t) i) :=
    congrFun (congrFun start i) false
  have labels := tour_labels e (0 : Fin 3) hd p t (simpleWeight B) rfl
  have edge0 := visit_next t (0 : Fin 3) (1 : Fin 3) rfl
  have edge2 := visit_next t (1 : Fin 3) (2 : Fin 3) rfl
  have edge1 := visit_last t (2 : Fin 3) (by decide)
  rw [← horder] at edge0 edge1 edge2
  change t.val 0 = 2 at edge0
  change t.val 2 = 1 at edge2
  change t.val 1 = 0 at edge1
  refine ⟨t, horder.symm, pass, rfl, words, ?_, ?_, ?_, ?_, ?_⟩
  · change List.ofFn (fun i : Position 2 => f (0, i, false)) = _
    rw [show (fun i : Position 2 => f (0, i, false)) =
      e ∘ cityWord p.path (visitOrder t) from funext atRow, ← List.map_ofFn, words]
    rfl
  · change ((firstRead p (firstSite p 0)).map f).sum = e 3
    rw [next_at e p (visitOrder t) f start 0 (by decide), ← horder]
    rfl
  · change ((firstRead p (firstSite p 1)).map f).sum = e 2
    rw [next_at e p (visitOrder t) f start 1 (by decide), ← horder]
    rfl
  · change firstRead p (firstSite p 2) = []
    rw [firstRead, first_index]
    rfl
  · rw [labels, Fin.prod_univ_three]
    rw [edge0, edge1, edge2]
    simp only [simpleWeight, mul_right_comm]

/-- Encode the allowed comparator inputs and outputs 0 through 5. -/
noncomputable def comparatorWord {F : Type} [Field F] [Algebra Bit F]
    {m : ℕ} (frame : BitFrame F m) (room : 3 ≤ m) : Fin 6 ↪ F where
  toFun i := frame.word 3 i.val
  inj' := by
    intro i j h
    let cast := Fin.castLEEmb (by decide : 6 ≤ 2 ^ 3)
    exact cast.injective (frame.word_injective room (a₁ := cast i) (a₂ := cast j) h)

/-- Binary words in the coefficient frame give integer labels, so the
field sum of labels 4 and 3 has label 7. The helper is outside 0 through 5. -/
theorem comparator_five {F : Type} [Field F] [CharP F 2] [Algebra Bit F]
    {m : ℕ} (frame : BitFrame F m) (room : 3 ≤ m) :
    let e := comparatorWord frame room
    ∀ c d : Fin 6, ∀ z w : F,
      (c ≤ d ∧ e d = e 4 + e 3 + e c ∧ (z = 0 ∨ e 3 + e c = 0) ∧
        w = 0 ∧ z + e 4 + e c = 0) ↔
      (c = 3 ∧ d = 4 ∧ z = frame.word 3 7 ∧ w = 0 ∧
        ∀ i : Fin 6, z ≠ e i) := by
  dsimp only
  intro c d z w
  have xor43 : frame.word 3 4 + frame.word 3 3 = frame.word 3 7 := by
    simp [BitFrame.word, BitFrame.put, Fin.sum_univ_succ, scalarBit]
    ac_rfl
  have outside (i : Fin 6) : frame.word 3 7 ≠ frame.word 3 i.val := by
    intro eq
    have same := frame.word_injective room (a₁ := (7 : Fin (2^3)))
      (a₂ := Fin.castLE (by decide : 6 ≤ 2^3) i) eq
    have val := congrArg Fin.val same
    change 7 = i.val at val
    omega
  rw [comparator_gate (comparatorWord frame room), min_eq_right (by decide : (3 : Fin 6) ≤ 4),
    max_eq_left (by decide : (3 : Fin 6) ≤ 4)]
  change (c = 3 ∧ d = 4 ∧ z = frame.word 3 4 + frame.word 3 c.val ∧ w = 0) ↔ _
  constructor
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    exact ⟨rfl, rfl, xor43, rfl, fun i => xor43 ▸ outside i⟩
  · rintro ⟨rfl, rfl, hz, rfl, _⟩
    exact ⟨rfl, rfl, hz.trans xor43.symm, rfl⟩

end Andreev.Pictures

#print axioms Andreev.Pictures.three_city_example
#print axioms Andreev.Pictures.comparator_five
