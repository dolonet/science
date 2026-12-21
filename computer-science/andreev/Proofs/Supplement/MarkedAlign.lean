import MarkedModel

namespace Andreev.Marked

open Andreev.Network

variable {V E I A X B T B' T' : Type} {H : Graph V E I}
  {u v : T → B} {u' v' : T' → B'}

/-- Reindex the host without changing the graph it represents. -/
theorem align (M : CopyMap H u' v') (i : T ≃ T') (j : B ≃ B')
    (hu : ∀ a, u' (i a) = j (u a)) (hv : ∀ a, v' (i a) = j (v a)) :
    ∃ L : CopyMap H u v, ∀ a, a ∈ Set.range L.place ↔ i a ∈ Set.range M.place := by
  let p := M.place.trans i.symm.toEmbedding
  have kept (a : T) : a ∈ Set.range p ↔ i a ∈ Set.range M.place := by
    constructor
    · rintro ⟨e, rfl⟩
      exact ⟨e, (i.apply_symm_apply _).symm⟩
    · rintro ⟨e, h⟩
      exact ⟨e, i.symm_apply_eq.mpr h⟩
  have hp (e : E) : i (p e) = M.place e := i.apply_symm_apply _
  refine ⟨⟨p, M.owner ∘ j, M.covers.comp j.surjective, ?_, ?_, ?_⟩, kept⟩
  · intro e
    simp only [Function.comp_apply, ← hu, ← hv, hp]
    exact M.ends e
  · intro a ha
    simp only [Function.comp_apply, ← hu, ← hv]
    exact M.same _ (mt (kept a).mpr ha)
  · intro P h x y he hx
    have move (t : T') (ht : t ∉ Set.range M.place) :
        P (j.symm (u' t)) ↔ P (j.symm (v' t)) := by
      obtain ⟨a,rfl⟩ := i.surjective t
      rw [hu,hv,j.symm_apply_apply,j.symm_apply_apply]
      exact h _ (mt (kept a).mp ht)
    simpa using M.propagate (fun b => P (j.symm b)) move (j x) (j y) he (by simpa using hx)

private theorem eqv_of_range (a : B ↪ X) (b : B' ↪ X) (he : Set.range a = Set.range b) :
    ∃ f : B ≃ B', ∀ x, b (f x) = a x := by
  have h (x : B) : ∃ y, b y = a x := by
    rw [← Set.mem_range, ← he]
    exact ⟨x, rfl⟩
  choose f hf using h
  have bij : Function.Bijective f := by
    constructor
    · intro x y heq
      apply a.injective
      rw [← hf, ← hf, heq]
    · intro y
      obtain ⟨x,hx⟩ := (show b y ∈ Set.range a by rw [he]; exact ⟨y,rfl⟩)
      exact ⟨x,b.injective ((hf x).trans hx)⟩
  exact ⟨Equiv.ofBijective f bij, hf⟩

namespace Model

variable {s t : A → X} {m : ℕ}

theorem vertex_range (M : Model H s t m) (x : X) :
    x ∈ Set.range M.vertex ↔ ∃ a, M.mark a ≠ 0 ∧ (s a = x ∨ t a = x) := by
  constructor
  · rintro ⟨b,rfl⟩
    obtain ⟨i,hi⟩ := M.incident b
    refine ⟨M.edge i, (M.marked _).mpr ⟨i,rfl⟩, ?_⟩
    rw [← M.left, ← M.right]
    exact hi.imp (congrArg M.vertex) (congrArg M.vertex)
  · rintro ⟨a,ha,hx⟩
    obtain ⟨i,rfl⟩ := (M.marked _).mp ha
    exact hx.elim (fun h => ⟨_,(M.left i).trans h⟩) (fun h => ⟨_,(M.right i).trans h⟩)

/-- The ternary word determines the resulting multigraph up to isomorphism. -/
theorem isomorphic {V' E' I' : Type} {H' : Graph V' E' I'}
    (M : Model H s t m) (N : Model H' s t m) (h : M.mark = N.mark) :
    ∃ (f : V ≃ V') (g : E ≃ E'), ∀ e,
      (f (H.src e) = H'.src (g e) ∧ f (H.dst e) = H'.dst (g e)) ∨
      (f (H.src e) = H'.dst (g e) ∧ f (H.dst e) = H'.src (g e)) := by
  obtain ⟨i,hi⟩ := eqv_of_range M.edge N.edge (by ext; rw [← M.marked, ← N.marked, h])
  obtain ⟨j,hj⟩ := eqv_of_range M.vertex N.vertex (by ext; rw [M.vertex_range, N.vertex_range, h])
  obtain ⟨L,hL⟩ := align (u := M.u) (v := M.v) N.copy i j
    (by intro a; apply N.vertex.injective; rw [N.left, hi, hj, M.left])
    (by intro a; apply N.vertex.injective; rw [N.right, hi, hj, M.right])
  have kept_at {W D J : Type} {G : Graph W D J} (O : Model G s t m) (a : O.T) :
      a ∈ Set.range O.copy.place ↔ O.mark (O.edge a) = 2 := by
    rw [O.kept]
    simp [Set.mem_range, O.edge.injective.eq_iff]
  apply same_marks_isomorphic M.copy L
  ext a
  rw [hL, kept_at, kept_at, hi, h]

end Model

#print axioms align
#print axioms Model.vertex_range
#print axioms Model.isomorphic

end Andreev.Marked
