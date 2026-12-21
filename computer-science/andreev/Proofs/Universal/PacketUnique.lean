import PacketCombine
import PacketDecode

namespace Andreev.Subfield

open Function Finset Polynomial Andreev.Two Matrix

variable {F K V : Type} [Field F] [Field K] [Algebra F K] [Fintype F] [Fintype K]
  [Fintype V] {r : ℕ} {q : Extension F K r} {a : Sites q V}
  {b : OrbitBasis a} {g : Front a} [DecidableEq K] {t : Tune q}
  {M : Matrix V V F} (s : Setting b g t M)

noncomputable def Front.input (g : Front a) (v : V → F) : K[X] :=
  (g.data_unique (fun i => algebraMap F K (v i))).exists.choose

theorem Front.input_data (g : Front a) (v : V → F) :
    g.Data (fun i => algebraMap F K (v i)) (g.input v) :=
  (g.data_unique _).exists.choose_spec

noncomputable def Setting.output (v : V → F) : K[X] :=
  (b.back_unique (s.packet (g.input v))).exists.choose

theorem Setting.output_data (v : V → F) :
    b.Back (s.packet (g.input v)) (s.output v) :=
  (b.back_unique _).exists.choose_spec

noncomputable def Setting.poly (v : V → F) := s.output v + C t.β * g.input v

theorem Setting.poly_fits (v : V → F) : s.Fits v (s.poly v) :=
  (s.combine (g.input_data v) (s.output_data v)).1

theorem Setting.poly_site (v : V → F) (i : V) :
    (s.poly v).eval (a.x i) = siteSymbol g b t i (v i,(M *ᵥ v) i) :=
  (s.combine (g.input_data v) (s.output_data v)).2 i

theorem Setting.exact_fit (v : V → F) (Z : K[X]) : s.Fits v Z ↔ Z = s.poly v := by
  constructor
  · intro pass
    have eq := (b.back_unique _).unique (s.decode pass (g.input_data v)) (s.output_data v)
    exact sub_eq_iff_eq_add.mp eq
  · rintro rfl
    exact s.poly_fits v

theorem Setting.injective : Injective s.poly := by
  intro v w eq
  funext i
  have he := congrArg (Polynomial.eval (a.x i)) eq
  rw [s.poly_site,s.poly_site] at he
  exact congrArg Prod.fst (site_inj g b t i he)

#print axioms Front.input_data
#print axioms Setting.output_data
#print axioms Setting.poly_fits
#print axioms Setting.poly_site
#print axioms Setting.exact_fit
#print axioms Setting.injective

end Andreev.Subfield
