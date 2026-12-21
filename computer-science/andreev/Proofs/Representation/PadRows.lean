import ChooseFactors
import PaddedTests
import OrbitTables

namespace Andreev.Bit

open scoped BigOperators

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {K : I → Type} [∀ i, Field (K i)] [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]
  {z : ∀ i, Numbering (K i)} {U Z : ∀ i, Finset (K i)} {S : ∀ i, K i → Set (K i)}

theorem FieldTime.rootValues (field : FieldTime x z)
    (zeros : TestTime x z (fun i a => a ∈ Z i)) :
    MapTime x z z (fun i a => (Andreev.rootProduct (Z i)).eval a) := by
  refine MapTime.build _ field.size field.size ?_
  intro J B _ w s a env ha
  have fld := field.pull s env
  let factor (j : J) (b : K (s j)) := if b ∈ Z (s j) then a j - b else 1
  refine (fld.prod fld.size factor ?_).congr (fun _ => rfl) ?_
  · intro L C _ v t b input hb
    have old := input.trans (env.reindex t)
    have f := field.pull (s ∘ t) old
    exact ValueTime.iteProp ((zeros.pull (s ∘ t) old).apply hb)
      (f.sub (ha.pull t input) hb) f.one
  · intro j
    have hfilter : Finset.univ.filter (fun b => b ∈ Z (s j)) = Z (s j) := by
      ext b
      simp
    have heval : (∏ b, factor j b) = (Andreev.rootProduct (Z (s j))).eval (a j) := by
      rw [Andreev.rootProduct, Polynomial.eval_prod, ← hfilter, Finset.prod_filter]
      simp only [factor, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    exact congrArg (fun b => marks ((z (s j)).rank b).val) heval

theorem FieldTime.paddedRows (field : FieldTime x z)
    (keep : TestTime x z (fun i a => a ∈ U i))
    (zeros : TestTime x z (fun i a => a ∈ Z i))
    (cells : TestTime x (fun i => (z i).prod (z i)) (fun i a => a.2 ∈ S i a.1)) :
    TestTime x (fun i => (z i).prod (z i))
      (fun i a => a.2 ∈ Andreev.paddedRow (U i) (Z i) (S i) a.1) := by
  refine TestTime.build _ (field.size.prod field.size) ?_
  intro J B _ w s p env hp
  have fld := field.pull s env
  have ha := hp.fst fld.size
  have hb := hp.snd fld.size
  have hr := ((field.rootValues zeros).pull s env).apply fld.size ha
  have himage : TestTime w (fun j => z (s j))
      (fun j c => c ∈ S (s j) (p j).1 ∧
        (Andreev.rootProduct (Z (s j))).eval (p j).1 * c = (p j).2) := by
    refine TestTime.build _ fld.size ?_
    intro L C _ v t c input hc
    have old := input.trans (env.reindex t)
    have f := field.pull (s ∘ t) old
    have hcell := (cells.pull (s ∘ t) old).apply ((ha.pull t input).pair hc f.size)
    exact hcell.truthAnd ((f.mul (hr.pull t input) hc).eq (hb.pull t input))
  have hk := (keep.pull s env).apply ha
  have hz := (zeros.pull s env).apply ha
  have hfree := (hz.cond (hb.eq fld.zero) (WordTime.fixed w [true]))
  refine (hk.cond (himage.any fld.size) hfree).congr (fun _ => rfl) ?_
  intro j
  by_cases hu : (p j).1 ∈ U (s j)
  · simp [Andreev.paddedRow, hu, Set.mem_image]
  · by_cases hz' : (p j).1 ∈ Z (s j)
    · simp [Andreev.paddedRow, hu, hz']
    · simp [Andreev.paddedRow, hu, hz', truthBit_iff]

#print axioms FieldTime.rootValues
#print axioms FieldTime.paddedRows

end Andreev.Bit
