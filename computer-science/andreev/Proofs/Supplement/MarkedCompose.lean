import MarkedModel

namespace Andreev.Marked

open Andreev.Network

/-- Compose two marked minor models within the host model's edge budget. -/
theorem Model.trans {V E I W D J A X : Type} {H : Graph V E I} {G : Graph W D J}
    {s t : A → X} {m n : ℕ} (N : Model H G.src G.dst n) (M : Model G s t m) :
    Nonempty (Model H s t m) := by
  classical
  -- Keep the host vertices over the vertices of the intermediate model.
  let B := {p : M.B × N.B // M.copy.owner p.1 = N.vertex p.2}
  let active (b : M.B) := ∃ y, M.copy.owner b = N.vertex y
  let T := {i : M.T // active (M.u i) ∧ active (M.v i) ∧
    (i ∉ Set.range M.copy.place ∨ i ∈ Set.range (M.copy.place ∘ N.edge))}
  let pick (b : M.B) (h : active b) : B :=
    ⟨(b, Classical.choose h), Classical.choose_spec h⟩
  let u (i : T) := pick (M.u i.1) i.2.1
  let v (i : T) := pick (M.v i.1) i.2.2.1
  let owner (p : B) := N.copy.owner p.1.2
  have vertex_injective : Function.Injective (fun p : B => p.1.1) := by
    intro p q hpq
    apply Subtype.ext (Prod.ext hpq (N.vertex.injective ?_))
    exact p.2.symm.trans ((congrArg M.copy.owner hpq).trans q.2)
  have oldEnds (j : N.T) :
      let i := M.copy.place (N.edge j)
      (M.copy.owner (M.u i) = N.vertex (N.u j) ∧
        M.copy.owner (M.v i) = N.vertex (N.v j)) ∨
      (M.copy.owner (M.u i) = N.vertex (N.v j) ∧
        M.copy.owner (M.v i) = N.vertex (N.u j)) := by
    dsimp only
    rw [N.left, N.right]
    exact M.copy.ends (N.edge j)
  let pull : N.T ↪ T := {
    toFun := fun j => ⟨M.copy.place (N.edge j), by
      refine ⟨?_, ?_, Or.inr ⟨j, rfl⟩⟩
      · rcases oldEnds j with ⟨hl, _⟩ | ⟨hl, _⟩
        · exact ⟨N.u j, hl⟩
        · exact ⟨N.v j, hl⟩
      · rcases oldEnds j with ⟨_, hr⟩ | ⟨_, hr⟩
        · exact ⟨N.v j, hr⟩
        · exact ⟨N.u j, hr⟩⟩
    inj' := fun _ _ h => N.edge.injective (M.copy.place.injective (congrArg Subtype.val h)) }
  let place : E ↪ T := N.copy.place.trans pull
  have newEnds (j : N.T) :
      ((u (pull j)).1.2 = N.u j ∧ (v (pull j)).1.2 = N.v j) ∨
      ((u (pull j)).1.2 = N.v j ∧ (v (pull j)).1.2 = N.u j) := by
    rcases oldEnds j with ⟨hl, hr⟩ | ⟨hl, hr⟩
    · exact Or.inl ⟨N.vertex.injective ((u (pull j)).2.symm.trans hl),
        N.vertex.injective ((v (pull j)).2.symm.trans hr)⟩
    · exact Or.inr ⟨N.vertex.injective ((u (pull j)).2.symm.trans hl),
        N.vertex.injective ((v (pull j)).2.symm.trans hr)⟩
  have oldContract (i : T) (hi : i.1 ∉ Set.range M.copy.place) :
      i ∉ Set.range place := by
    rintro ⟨e, he⟩
    exact hi ⟨N.edge (N.copy.place e), congrArg Subtype.val he⟩
  have newContract (j : N.T) (hj : j ∉ Set.range N.copy.place) :
      pull j ∉ Set.range place := by
    rintro ⟨e, he⟩
    exact hj ⟨e, pull.injective he⟩
  let edgeSubtype : T ↪ M.T := Function.Embedding.subtype _
  letI : Fintype M.T := M.finite
  letI : Fintype T := Fintype.ofInjective edgeSubtype edgeSubtype.injective
  refine ⟨{
    B := B
    T := T
    finite := inferInstance
    bound := (Fintype.card_le_of_injective edgeSubtype edgeSubtype.injective).trans M.bound
    edge := edgeSubtype.trans M.edge
    vertex := ⟨fun p => M.vertex p.1.1, fun _ _ h =>
      vertex_injective (M.vertex.injective h)⟩
    u := u
    v := v
    left := fun i => M.left i.1
    right := fun i => M.right i.1
    copy := {
      place := place
      owner := owner
      covers := ?_
      ends := ?_
      same := ?_
      propagate := ?_ } }⟩
  · intro x
    obtain ⟨y, hy⟩ := N.copy.covers x
    obtain ⟨b, hb⟩ := M.copy.covers (N.vertex y)
    exact ⟨⟨(b, y), hb⟩, hy⟩
  · intro e
    change (N.copy.owner (u (pull (N.copy.place e))).1.2 = H.src e ∧
        N.copy.owner (v (pull (N.copy.place e))).1.2 = H.dst e) ∨
      (N.copy.owner (u (pull (N.copy.place e))).1.2 = H.dst e ∧
        N.copy.owner (v (pull (N.copy.place e))).1.2 = H.src e)
    rcases newEnds (N.copy.place e) with ⟨hl, hr⟩ | ⟨hl, hr⟩
    · rw [hl, hr]
      exact N.copy.ends e
    · rw [hl, hr]
      simpa only [and_comm, or_comm] using N.copy.ends e
  · intro i hi
    change owner (u i) = owner (v i)
    rcases i.2.2.2 with hm | ⟨j, hj⟩
    · apply congrArg N.copy.owner
      exact N.vertex.injective ((u i).2.symm.trans ((M.copy.same _ hm).trans (v i).2))
    · have hji : pull j = i := Subtype.ext hj
      subst i
      have hn : j ∉ Set.range N.copy.place := by
        rintro ⟨e, rfl⟩
        exact hi ⟨e, rfl⟩
      change N.copy.owner (u (pull j)).1.2 = N.copy.owner (v (pull j)).1.2
      rcases newEnds j with ⟨hl, hr⟩ | ⟨hl, hr⟩
      · rw [hl, hr]
        exact N.copy.same j hn
      · rw [hl, hr]
        exact (N.copy.same j hn).symm
  · intro P hP
    -- Quantify over all compatible intermediate vertices, including the empty
    -- case at host vertices outside the intermediate model.
    let P₀ (b : M.B) := ∀ y (h : M.copy.owner b = N.vertex y), P ⟨(b, y), h⟩
    let Q (y : N.B) := ∀ b (h : M.copy.owner b = N.vertex y), P ⟨(b, y), h⟩
    have oldInvariant (i : M.T) (hi : i ∉ Set.range M.copy.place) :
        P₀ (M.u i) ↔ P₀ (M.v i) := by
      have hm := M.copy.same i hi
      have lifted (y : N.B) (hu : M.copy.owner (M.u i) = N.vertex y)
          (hv : M.copy.owner (M.v i) = N.vertex y) :
          P ⟨(M.u i, y), hu⟩ ↔ P ⟨(M.v i, y), hv⟩ := by
        let j : T := ⟨i, ⟨⟨y, hu⟩, ⟨y, hv⟩, Or.inl hi⟩⟩
        have eu : u j = ⟨(M.u i, y), hu⟩ := vertex_injective rfl
        have ev : v j = ⟨(M.v i, y), hv⟩ := vertex_injective rfl
        rw [← eu, ← ev]
        exact hP j (oldContract j hi)
      constructor
      · intro hp y hv
        exact (lifted y (hm.trans hv) hv).mp (hp y (hm.trans hv))
      · intro hp y hu
        exact (lifted y hu (hm.symm.trans hu)).mpr (hp y (hm.symm.trans hu))
    -- Old contractions make P constant over each intermediate vertex.
    have fiber (p : B) : Q p.1.2 ↔ P p := by
      constructor
      · exact fun h => h p.1.1 p.2
      · intro hp b hb
        have start : P₀ p.1.1 := by
          intro y hy
          exact (@vertex_injective p ⟨(p.1.1, y), hy⟩ rfl) ▸ hp
        exact (M.copy.propagate P₀ oldInvariant p.1.1 b (p.2.trans hb.symm) start)
          p.1.2 hb
    have newInvariant (j : N.T) (hj : j ∉ Set.range N.copy.place) :
        Q (N.u j) ↔ Q (N.v j) := by
      have h := (fiber (u (pull j))).trans ((hP (pull j) (newContract j hj)).trans
        (fiber (v (pull j))).symm)
      rcases newEnds j with ⟨hl, hr⟩ | ⟨hl, hr⟩
      · rwa [hl, hr] at h
      · rw [hl, hr] at h
        exact h.symm
    intro p q hpq hp
    exact (fiber q).mp (N.copy.propagate Q newInvariant _ _ hpq ((fiber p).mpr hp))

#print axioms Andreev.Marked.Model.trans

end Andreev.Marked
