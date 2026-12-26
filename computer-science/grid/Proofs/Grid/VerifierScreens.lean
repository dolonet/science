import Grid.VerifierRows

/-!
Rectangular screens and the actual search families counted in the paper.
The input is a complete array of bits, one per support, together with a
little-endian budget. Holding the screen and budget length fixed suffices
to fix the entire formula, including all geometric constants.
-/
namespace Grid.Verifier
open Finset Gate Fixed

variable {G : Type} [AddCommGroup G] [DecidableEq G] {X : Finset G}

def represents (X : Finset G) (full : Bool) (f : Address X → Bool) (budget : ℕ) : Prop :=
  ∃ D : Finset (Finset (Finset G)),
    D ⊆ (if full then fullSearches X else searches X) ∧ D.card ≤ budget ∧
    ∀ E : Address X, f E = true ↔ ∃ d ∈ D, E.val ∈ d

theorem member_support {full : Bool} {D : Finset (Finset (Finset G))}
    (hd : D ⊆ (if full then fullSearches X else searches X)) :
    D.biUnion id ⊆ X.powerset := by
  intro E hE
  obtain ⟨d,h,h'⟩ := mem_biUnion.mp hE
  obtain ⟨A,B,T,_,_,rfl⟩ := Certificate.allowed_iff.mpr (hd h)
  exact mem_powerset.mpr (mem_table.mp h').1

theorem represents_iff (X : Finset G) (full : Bool) (f : Address X → Bool) (budget : ℕ) :
    represents X full f budget ↔
      Certificate.Dictionary X full
        ((univ.filter (fun E : Address X => f E = true)).image Subtype.val) budget := by
  have he (E : Address X) :
      E.val ∈ (univ.filter (fun F : Address X => f F = true)).image Subtype.val ↔
      f E = true := by
    constructor
    · intro h
      obtain ⟨F,hF,hv⟩ := mem_image.mp h
      rw [← (show F = E from Subtype.ext hv)]
      exact (mem_filter.mp hF).2
    · exact fun h => mem_image.mpr ⟨E,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩
  constructor
  · rintro ⟨D,hd,hk,h⟩
    refine ⟨D,hk,fun _ ha => Certificate.allowed_iff.mpr (hd ha),?_⟩
    apply Subset.antisymm
    · intro E hE
      let F : Address X := ⟨E,member_support hd hE⟩
      exact (he F).mpr ((h F).mpr (mem_biUnion.mp hE))
    · intro E hE
      obtain ⟨F,hF,rfl⟩ := mem_image.mp hE
      exact mem_biUnion.mpr ((h F).mp (mem_filter.mp hF).2)
  · rintro ⟨D,hk,hd,h⟩
    refine ⟨D,fun _ ha => Certificate.allowed_iff.mp (hd _ ha),hk,?_⟩
    intro E
    rw [← he,← h,mem_biUnion]
    rfl

variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℤ}

/-- Proposition 17, verifier part, for both dictionary families on a box.
The bounds are in terms of table length plus the number of budget bits.
The formula uses no oracle for validity or for the value of a search. -/
theorem rectangular_verifier (hn : ∀ i, 1 ≤ n i) (full : Bool) (k : ℕ) :
    let X := screen n
    let m := 2^X.card + k
    Fintype.card (Count X.card ⊕ Data X.card) ≤ witnessBound m ∧
    (Fixed.check X full k).2.cost ≤ fixedBound m ∧
    ∀ (b : Fin k → Bool) (f : Address X → Bool),
      represents X full f (Complexity.Projection.value b) ↔
      ∃ t w, eval (fill b t w f) (Fixed.check X full k).2 = true := by
  have hx : (screen n).Nonempty :=
    ⟨1,mem_screen.mpr fun i => ⟨le_rfl,hn i⟩⟩
  obtain ⟨hd,hc,h⟩ := fixed_verifier (axes ι) hx full k
  exact ⟨hd,hc,fun b f => (represents_iff ..).trans (h b f)⟩

end Grid.Verifier
