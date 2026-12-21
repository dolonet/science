import PacketLists

namespace Andreev.Subfield

open Function Finset Polynomial Andreev.Two Matrix

variable {F K V : Type} [Field F] [Field K] [Algebra F K] [Fintype F] [Fintype K]
  [Fintype V] {r : ℕ} {q : Extension F K r} {a : Sites q V}
  {b : OrbitBasis a} {g : Front a} [DecidableEq K] {t : Tune q}
  {M : Matrix V V F} (s : Setting b g t M)

theorem Setting.matches (P : V → F → F → Prop) (Z : K[X])
    (hd : Z ∈ degreeLT K g.A.card) :
    (∀ z ∈ b.rows g, Z.eval z ∈ s.lists P z) ↔
      ∃ v : V → F, (∀ i, P i (v i) ((M *ᵥ v) i)) ∧ Z = s.poly v := by
  constructor
  · intro pass
    have sites (i : V) := (s.site P i _).mp (pass _ (b.front_mem g (g.cover i)))
    choose v c allowed read using sites
    have fit : s.Fits v Z :=
      ⟨hd, fun i => ⟨c i, read i⟩,
        fun z hz absent => (pass z (b.front_mem g hz)).2.1 hz absent,
        fun j => ⟨(pass _ (b.row_t g j)).2.2.1 j rfl,
          (pass _ (b.row_w g j)).2.2.2 j rfl⟩⟩
    have eq := (s.exact_fit v Z).mp fit
    refine ⟨v, ?_, eq⟩
    intro i
    have readings := (s.poly_site v i).symm.trans (eq ▸ read i)
    have second : (M *ᵥ v) i = c i := congrArg Prod.snd (site_inj g b t i readings)
    rw [second]
    exact allowed i
  · rintro ⟨v, allowed, rfl⟩ z _
    obtain ⟨_, _, fixed, tests⟩ := s.poly_fits v
    refine ⟨?_, fixed z, ?_, ?_⟩
    · rintro i rfl
      exact ⟨v i, (M *ᵥ v) i, allowed i, s.poly_site v i⟩
    · rintro j rfl
      exact (tests j).1
    · rintro j rfl
      exact (tests j).2

#print axioms Setting.matches

end Andreev.Subfield
