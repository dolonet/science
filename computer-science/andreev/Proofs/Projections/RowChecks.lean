import SiteTests
import RowAddresses
import TraceControlsRows

namespace Andreev.Two

open Polynomial DG29.TraceControls

variable {F K X J D R : Type} [Field F] [Field K] [Algebra F K] [Fintype F] [Fintype K]
  [Fintype X] [Fintype J] [DecidableEq F] [DecidableEq K]
  {q : SquareField F K} {x : X ↪ Option F} {r : J → Reflection F}

namespace Settings

variable (s : Settings q X J) (g : Geometry q x r) (e : D ⊕ R ≃ X)

noncomputable def rows : RowSystem F K X g.Aux D R g.T where
  address := g.address
  site := e
  readings := s.reader g
  auxiliary := Sum.elim (fun _ => q.lineTest s.moved 1)
    (fun i => q.lineTest s.moved (s.direction i))
  auxiliary_nonzero := by
    rintro (_|i)
    · exact q.lineTest_ne s.moved one_ne_zero
    · exact q.lineTest_ne s.moved (s.direction_ne i)

theorem second_reading (f p : Polynomial F) (i : X) :
    (s.rows g e).polySecond (s.joined f p) i =
      p.eval (g.chart.site i) / g.scale i := by
  change (s.reader g i ((s.joined f p).eval (g.address (.inl i)).val)).2 = _
  rw [g.addr_site,s.reader_at]

private theorem pointwiseEq {A B : Type} {f g : A → B} : f = g ↔ ∀ i, f i = g i :=
  ⟨congrFun,funext⟩

theorem tests_iff (Z : Polynomial K) :
    (s.rows g e).polyAuxiliary Z = 0 ↔
      (∀ u ∈ g.A, (∀ i, g.chart.site i ≠ u) →
        q.lineTest s.moved 1 (Z.eval (algebraMap F K u)) = 0) ∧
      ∀ i : Back X J, onLine F (s.direction i) (Z.eval (g.back i)) := by
  rw [pointwiseEq, Sum.forall]
  refine and_congr ?_ ?_
  · change (∀ u : g.Extra,
      q.lineTest s.moved 1 (Z.eval (g.address (.inr (.inl u))).val) = 0) ↔ _
    simp only [g.addr_extra,Subtype.forall,and_imp]
  · change (∀ i : Back X J,
      q.lineTest s.moved (s.direction i) (Z.eval (g.address (.inr (.inr i))).val) = 0) ↔ _
    refine forall_congr' fun i => ?_
    rw [g.addr_back,q.lineTest_iff s.moved (s.direction_ne i)]

theorem inputs_iff (Z : Polynomial K) (a : X → F) :
    (s.rows g e).polyFirst Z = a ↔
      ∀ i, (s.reader g i (Z.eval (algebraMap F K (g.chart.site i)))).1 = a i := by
  rw [pointwiseEq]
  change (∀ i, (s.reader g i (Z.eval (g.address (.inl i)).val)).1 = a i) ↔ _
  simp only [g.addr_site]

end Settings

#print axioms Settings.rows
#print axioms Settings.second_reading
#print axioms Settings.tests_iff
#print axioms Settings.inputs_iff

end Andreev.Two
