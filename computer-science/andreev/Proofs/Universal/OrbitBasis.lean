import OrbitSpan

namespace Andreev.Subfield

open Function

variable {F K V : Type} [Field F] [Field K] [Algebra F K] [Fintype F] [Fintype K]
  [Fintype V] {r : ℕ} {q : Extension F K r}

structure OrbitBasis (a : Sites q V) where
  w : V × V → K
  full : ∀ j, q.Full (w j)
  separate : Injective (q.key ∘ w)
  independent : LinearIndependent K (fun j => direction a.x (w j) (q.σ (w j)))

variable {a : Sites q V} (b : OrbitBasis a)

noncomputable def OrbitBasis.t (j : V × V) := q.σ (b.w j)

noncomputable def OrbitBasis.node (p : (V × V) × Fin r) : K :=
  q.σ^[p.2.val] (b.t p.1)

theorem OrbitBasis.turn (j : V × V) (l : Fin r) :
    b.node (j,l) = q.σ (q.σ^[l.val] (b.w j)) := by
  rw [OrbitBasis.node, OrbitBasis.t, ← iterate_succ_apply, iterate_succ_apply']

theorem OrbitBasis.inj : Injective b.node := by
  rintro ⟨j,l⟩ ⟨j',l'⟩ eq
  rw [b.turn,b.turn] at eq
  have same := q.σ.injective eq
  have e : j = j' := b.separate ((q.key_eq _ _).mpr
    (orbit_intersection q.σ (q.cycle _) (q.cycle _) l l' same))
  subst j'
  exact Prod.ext rfl (b.full j same)

theorem OrbitBasis.off (p : (V × V) × Fin r) : q.σ (b.node p) ≠ b.node p := by
  rcases p with ⟨j,l⟩
  intro eq
  rw [b.turn] at eq
  have h := q.σ.injective eq
  rw [← iterate_succ_apply' q.σ l.val, iterate_succ_apply] at h
  exact (b.full j).moved ((q.σ.injective.iterate l.val) h)

#print axioms OrbitBasis
#print axioms OrbitBasis.turn
#print axioms OrbitBasis.inj
#print axioms OrbitBasis.off

end Andreev.Subfield
