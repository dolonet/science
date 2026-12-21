import MatrixDual
import OrbitKey
import NewDirection

namespace Andreev.Subfield

open Function Finset FiniteDimensional

variable {F K V : Type} [Field F] [Field K] [Algebra F K] [Fintype F] [Fintype K]
  [Fintype V] {r : ℕ} (q : Extension F K r)

structure Sites (q : Extension F K r) (V : Type) [Fintype V] where
  x : V → K
  inj : Injective x
  fix : ∀ i, q.σ (x i) = x i
  pos : 1 ≤ Fintype.card V
  fit : r * Fintype.card V ^ 2 ≤ Fintype.card F

variable {q} (a : Sites q V)

noncomputable def Sites.column (w : {w : K // q.Full w}) : V × V → K :=
  direction a.x w.val (q.σ w.val)

theorem site_dimension (K V : Type) [Field K] [Fintype V] :
    finrank K (⊤ : Submodule K (V × V → K)) = Fintype.card V ^ 2 := by
  rw [finrank_top, finrank_pi, Fintype.card_prod, pow_two]

theorem Sites.remains (S : Finset {s : Finset K // s.card ≤ r})
    (small : S.card < finrank K (⊤ : Submodule K (V × V → K))) :
    Submodule.span K (a.column '' {w | q.key w.val ∉ S}) = ⊤ := by
  rw [site_dimension] at small
  obtain ⟨used,bound,free⟩ := q.exclude S small
  let T := {w : {w : K // q.Full w} // q.key w.val ∉ S}
  have eq : Set.range (fun w : T => a.column w.val) =
      a.column '' {w | q.key w.val ∉ S} := by
    ext b
    constructor
    · rintro ⟨w,rfl⟩
      exact ⟨w.val,w.property,rfl⟩
    · rintro ⟨w,hw,rfl⟩
      exact ⟨⟨w,hw⟩,rfl⟩
  rw [← eq]
  apply matrix_span
  intro d hd
  obtain ⟨w,hw,out,hit⟩ := q.new_direction a.x a.inj a.fix a.pos a.fit used bound d hd
  exact ⟨⟨⟨w,hw⟩,free w out⟩,hit⟩

theorem Sites.span : Submodule.span K (Set.range a.column) = ⊤ := by
  have pos := a.pos
  have h := a.remains ∅ (by rw [site_dimension, card_empty]; positivity)
  simpa using h

#print axioms Sites
#print axioms site_dimension
#print axioms Sites.remains
#print axioms Sites.span

end Andreev.Subfield
