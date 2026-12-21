import RowChecks
import BackTests

namespace Andreev.Two

open Polynomial DG29.TraceControls

variable {F K X J D R : Type} [Field F] [Field K] [Algebra F K] [Fintype F] [Fintype K]
  [Fintype X] [Fintype J] [DecidableEq F] [DecidableEq K]
  {q : SquareField F K} {x : X ↪ Option F} {r : J → Reflection F}

namespace Settings

variable (s : Settings q X J) (g : Geometry q x r) (e : D ⊕ R ≃ X)

theorem fits_iff {a : X → F} {f p : Polynomial F}
    (hf : f ∈ degreeLT F g.A.card) (hp : p ∈ degreeLT F g.A.card) :
    ((s.rows g e).polyAuxiliary (s.joined f p) = 0 ∧
     (s.rows g e).polyFirst (s.joined f p) = a) ↔
      g.FirstFit a f ∧ g.BackFit (s.values g f) p := by
  rw [s.tests_iff,s.inputs_iff,← s.first_iff g (p := p) hf,← s.back_tests g f p hp]
  unfold joined
  tauto

/-- Only the first readings and the auxiliary tests occur in the uniqueness claim. -/
theorem unique_readout (a : X → F) :
    ∃! Z : Poly K g.A.card, (s.rows g e).polyAuxiliary Z.val = 0 ∧
      (s.rows g e).polyFirst Z.val = a := by
  obtain ⟨f,hf,uf⟩ := g.first_unique a
  obtain ⟨p,hp,up⟩ := s.unique_return g f
  refine ⟨⟨s.joined f p,SquareField.join_lt s.β hf.1 hp.1⟩,
    (s.fits_iff g e hf.1 hp.1).mpr ⟨hf,hp⟩,?_⟩
  rintro ⟨Z,hZ⟩ h
  obtain ⟨f',p',hf',hp',rfl⟩ := q.split_poly s.moved Z hZ
  obtain ⟨hf'',hp''⟩ := (s.fits_iff g e hf' hp').mp h
  have ef := uf f' hf''
  subst f'
  have ep := up p' hp''
  subst p'
  rfl

def Implements (M : (X → F) →ₗ[F] (X → F)) : Prop :=
  ∀ (a : X → F) (f p : Polynomial F), g.FirstFit a f → g.BackFit (s.values g f) p →
    ∀ i, p.eval (g.chart.site i) / g.scale i = M a i

theorem transfer_of_implements {M : (X → F) →ₗ[F] (X → F)}
    (h : s.Implements g M) :
    (s.rows g e).TransferProperty (lengthBound (Fintype.card J) (Fintype.card X)) M := by
  rw [← g.size]
  intro a
  obtain ⟨Z,⟨ha,hf⟩,hu⟩ := s.unique_readout g e a
  refine ⟨Z,ha,hf,?_,fun W u v => hu W ⟨u,v⟩⟩
  obtain ⟨f,p,hf',hp',hz⟩ := q.split_poly s.moved Z.val Z.property
  change Z.val = s.joined f p at hz
  rw [hz] at ha hf ⊢
  obtain ⟨fa,pa⟩ := (s.fits_iff g e hf' hp').mp ⟨ha,hf⟩
  funext i
  exact (s.second_reading g e f p i).trans (h a f p fa pa i)

end Settings

#print axioms Settings.fits_iff
#print axioms Settings.unique_readout
#print axioms Settings.transfer_of_implements

end Andreev.Two
