import Grid.ThreeMatchingLabelled
import Grid.TripartiteBudget

/-! A cover of the three balanced parts by at most one part's worth of
triples is a perfect matching. -/
namespace Grid.ThreeMatching
open Finset
open Complexity.ThreeSAT (Formula Sat)
variable {a : ℕ}

abbrev Triple (a : ℕ) := Fin a × Fin a × Fin a

def vertexSet (t : Triple a) : Finset (Fin 3 × Fin a) :=
  {(0,t.1), (1,t.2.1), (2,t.2.2)}

def CoverByTriples (T : Finset (Triple a)) : Prop :=
  ∃ S : Finset (Triple a), S ⊆ T ∧ S.card ≤ a ∧
    ∀ x : Fin 3 × Fin a, ∃ t ∈ S, x ∈ vertexSet t

theorem perfect_iff_cover (T : Finset (Triple a)) : HasPerfect T ↔ CoverByTriples T := by
  constructor
  · rintro ⟨b,c,hb,hc,h⟩
    let row := fun i : Fin a => (i,b i,c i)
    let S := (univ : Finset (Fin a)).image row
    have hi : Function.Injective row := fun i j he => congrArg Prod.fst he
    have hS : S ⊆ T := by
      intro q hq
      obtain ⟨i,_,rfl⟩ := mem_image.mp hq
      exact h i
    have hcard : S.card ≤ a := by
      rw [show S = univ.image row from rfl,card_image_of_injective _ hi,card_univ,Fintype.card_fin]
    refine ⟨S,hS,hcard,?_⟩
    rintro ⟨part,x⟩
    fin_cases part
    · exact ⟨row x,mem_image_of_mem row (mem_univ x),by simp [vertexSet,row]⟩
    · obtain ⟨j,hj⟩ := Finite.injective_iff_surjective.mp hb x
      exact ⟨row j,mem_image_of_mem row (mem_univ j),by simp [vertexSet,row,hj]⟩
    · obtain ⟨j,hj⟩ := Finite.injective_iff_surjective.mp hc x
      exact ⟨row j,mem_image_of_mem row (mem_univ j),by simp [vertexSet,row,hj]⟩
  · rintro ⟨S,hST,hcard,hcover⟩
    have chooseRow (x : Fin a) : ∃ t ∈ S, t.1 = x := by
      obtain ⟨t,ht,he⟩ := hcover (0,x)
      exact ⟨t,ht,by simpa [vertexSet,eq_comm] using he⟩
    choose row hrow hfirst using chooseRow
    have hri : Function.Injective row := fun i j he => (hfirst i).symm.trans
      ((congrArg Prod.fst he).trans (hfirst j))
    have hR : (univ : Finset (Fin a)).image row = S := by
      refine eq_of_subset_of_card_le ?_ ?_
      · intro t ht
        obtain ⟨i,_,rfl⟩ := mem_image.mp ht
        exact hrow i
      · rw [card_image_of_injective _ hri,card_univ,Fintype.card_fin]
        exact hcard
    let b := fun i => (row i).2.1
    let c := fun i => (row i).2.2
    have hb : Function.Surjective b := by
      intro x
      obtain ⟨t,ht,hx⟩ := hcover (1,x)
      rw [← hR] at ht
      obtain ⟨i,_,rfl⟩ := mem_image.mp ht
      exact ⟨i,by simpa [b,vertexSet,eq_comm] using hx⟩
    have hc : Function.Surjective c := by
      intro x
      obtain ⟨t,ht,hx⟩ := hcover (2,x)
      rw [← hR] at ht
      obtain ⟨i,_,rfl⟩ := mem_image.mp ht
      exact ⟨i,by simpa [c,vertexSet,eq_comm] using hx⟩
    refine ⟨b,c,Finite.injective_iff_surjective.mpr hb,Finite.injective_iff_surjective.mpr hc,?_⟩
    intro x
    have he : (x,b x,c x) = row x := Prod.ext (hfirst x).symm rfl
    rw [he]
    exact hST (hrow x)

private theorem vertexSet_injective : Function.Injective (vertexSet (a:=a)) := by
  intro t s h
  have h₀ : (0,t.1) ∈ vertexSet s := h ▸ (by simp [vertexSet])
  have h₁ : (1,t.2.1) ∈ vertexSet s := h ▸ (by simp [vertexSet])
  have h₂ : (2,t.2.2) ∈ vertexSet s := h ▸ (by simp [vertexSet])
  exact Prod.ext (by simpa [vertexSet] using h₀)
    (Prod.ext (by simpa [vertexSet] using h₁) (by simpa [vertexSet] using h₂))

def blockPart (x : Fin (3*a)) : Fin 3 := (finProdFinEquiv.symm x).1

def blockSet (t : Triple a) : Finset (Fin (3*a)) :=
  (vertexSet t).image finProdFinEquiv

def tripartiteSets (T : Finset (Triple a)) : Finset (Finset (Fin (3*a))) :=
  T.image blockSet

theorem tripartite (T : Finset (Triple a)) : Tripartite.Partite blockPart (tripartiteSets T) := by
  intro S hS i hi j hj hp
  obtain ⟨t,_,rfl⟩ := mem_image.mp hS
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hj
  have hpart : x.1 = y.1 := by simpa [blockPart] using hp
  simp only [vertexSet,mem_insert,mem_singleton] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
  all_goals first | rfl | norm_num [Fin.ext_iff] at hpart

private theorem blockSet_injective : Function.Injective (blockSet (a:=a)) :=
  (Finset.image_injective finProdFinEquiv.injective).comp vertexSet_injective

theorem cover_iff_setCover (T : Finset (Triple a)) :
    CoverByTriples T ↔ Tripartite.CoverBudget (tripartiteSets T) a := by
  constructor
  · rintro ⟨S,hS,hcard,hcover⟩
    let U := S.image blockSet
    refine ⟨U,image_subset_image hS,?_,?_⟩
    · dsimp only [U]
      rw [card_image_of_injective _ blockSet_injective]
      exact hcard
    · intro x
      obtain ⟨t,ht,hv⟩ := hcover (finProdFinEquiv.symm x)
      exact ⟨blockSet t,mem_image_of_mem _ ht,mem_image.mpr
        ⟨finProdFinEquiv.symm x,hv,Equiv.apply_symm_apply _ _⟩⟩
  · rintro ⟨U,hU,hcard,hcover⟩
    let S := T.filter (fun t => blockSet t ∈ U)
    have hSU : S.image blockSet = U := by
      ext V
      constructor
      · rintro h
        obtain ⟨t,ht,rfl⟩ := mem_image.mp h
        exact (mem_filter.mp ht).2
      · intro h
        obtain ⟨t,ht,rfl⟩ := mem_image.mp (hU h)
        exact mem_image.mpr ⟨t,mem_filter.mpr ⟨ht,h⟩,rfl⟩
    refine ⟨S,filter_subset _ _,?_,?_⟩
    · rw [← hSU,card_image_of_injective _ blockSet_injective] at hcard
      exact hcard
    · intro x
      obtain ⟨V,hV,hx⟩ := hcover (finProdFinEquiv x)
      rw [← hSU] at hV
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hV
      obtain ⟨y,hy,hyx⟩ := mem_image.mp hx
      exact ⟨t,ht,finProdFinEquiv.injective hyx ▸ hy⟩

theorem tripartite_reduction {m k : ℕ} (F : Formula m k) :
    Sat F ↔ Tripartite.CoverBudget (tripartiteSets (labelledEdges F)) (width F) :=
  (labelled_reduction F).trans ((perfect_iff_cover _).trans (cover_iff_setCover _))

theorem tripartite_edge_bound {m k : ℕ} (F : Formula m k) :
    (tripartiteSets (labelledEdges F)).card ≤ (6*k*(k+1))^3 :=
  card_image_le.trans (labelled_edge_bound F)

theorem row_search_reduction {m k : ℕ} (F : Formula m k) (full : Bool) :
    let O := Tripartite.output blockPart (tripartiteSets (labelledEdges F)) (width F)
    Sat F ↔ Certificate.Dictionary (Complexity.Row.cells (O.1 + 2)) full
      (Complexity.Row.rowTable (Complexity.guarded O.2.1)) O.2.2 :=
  (tripartite_reduction F).trans (Tripartite.output_row_search (tripartite _) (width F) full)

end Grid.ThreeMatching
