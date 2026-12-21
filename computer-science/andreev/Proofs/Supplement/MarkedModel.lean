import MarkedPartition
import MarkedScan

namespace Andreev.Marked

open Andreev.Network

variable {V E I A X : Type} {H : Graph V E I} {s t : A → X} {m : ℕ}

/-- A subgraph of the host, with distinct edge IDs and an injective placement
of its vertices. The owner fibers are exactly the contracted regions. -/
structure Model (H : Graph V E I) (s t : A → X) (m : ℕ) where
  B : Type
  T : Type
  finite : Fintype T
  bound : @Fintype.card T finite ≤ m
  edge : T ↪ A
  vertex : B ↪ X
  u : T → B
  v : T → B
  left : ∀ i, vertex (u i) = s (edge i)
  right : ∀ i, vertex (v i) = t (edge i)
  copy : CopyMap H u v

namespace Model

/-- Zero omits an address, one contracts it, and two keeps it as an edge. -/
noncomputable def mark (M : Model H s t m) (a : A) : Fin 3 := by
  classical
  exact if a ∈ Set.range (M.edge ∘ M.copy.place) then 2 else
    if a ∈ Set.range M.edge then 1 else 0

theorem marked (M : Model H s t m) (a : A) :
    M.mark a ≠ 0 ↔ a ∈ Set.range M.edge := by
  classical
  unfold mark
  split
  · rename_i h
    obtain ⟨e, rfl⟩ := h
    exact iff_of_true (by decide) ⟨M.copy.place e, rfl⟩
  · split <;> simp_all

theorem kept (M : Model H s t m) (a : A) :
    M.mark a = 2 ↔ a ∈ Set.range (M.edge ∘ M.copy.place) := by
  classical
  unfold mark
  split_ifs <;> simp_all

theorem incident (M : Model H s t m) (b : M.B) : ∃ i, M.u i = b ∨ M.v i = b := by
  induction M.copy.connected b with
  | refl => exact ⟨_, Or.inl rfl⟩
  | tail _ step _ =>
    rcases step with ⟨a, ⟨_, hr⟩ | ⟨hr, _⟩⟩
    · exact ⟨a, Or.inr hr⟩
    · exact ⟨a, Or.inl hr⟩

def sharesEndpoint {B T : Type} (u v : T → B) (a b : T) : Prop :=
  ∃ x, (u a = x ∨ v a = x) ∧ (u b = x ∨ v b = x)

theorem addresses_connected {B T : Type} {u v : T → B} (root : T)
    (connected : ∀ x, Relation.ReflTransGen (DG285.Sign.Adjacent u v) (u root) x) :
    ∀ t, Relation.ReflTransGen (sharesEndpoint u v) root t := by
  let P (x : B) :=
    ∃ a, Relation.ReflTransGen (sharesEndpoint u v) root a ∧ (u a = x ∨ v a = x)
  have every (x : B) : P x := by
    induction connected x with
    | refl => exact ⟨root, Relation.ReflTransGen.refl, Or.inl rfl⟩
    | tail _ step ih =>
      obtain ⟨a, path, ha⟩ := ih
      rcases step with ⟨b, ⟨hl, hr⟩ | ⟨hl, hr⟩⟩
      · exact ⟨b, path.tail ⟨_, ha, Or.inl hl⟩, Or.inr hr⟩
      · exact ⟨b, path.tail ⟨_, ha, Or.inr hr⟩, Or.inl hl⟩
  intro t
  obtain ⟨a, path, ha⟩ := every (u t)
  exact path.tail ⟨u t, ha, Or.inl rfl⟩

theorem sparse [Fintype A] [DecidableEq A] (M : Model H s t m) (nbr : A → Finset A)
    (touch : ∀ i j, sharesEndpoint s t i j → j ∈ nbr i) : Sparse nbr m M.mark := by
  classical
  letI := M.finite
  let F := Finset.univ.filter (fun a => M.mark a ≠ 0)
  have f (i : A) : i ∈ F ↔ i ∈ Set.range M.edge := by simp [F, marked]
  have hit (i : M.T) : M.edge i ∈ F := (f _).mpr ⟨i,rfl⟩
  have eq : F = Finset.univ.image M.edge := by ext; simp [f, Set.mem_range]
  let r := M.copy.place H.anchor
  refine ⟨?_, M.edge r, hit r, ?_⟩
  · change F.card ≤ m
    rw [eq, Finset.card_image_of_injective _ M.edge.injective, Finset.card_univ]
    exact M.bound
  · intro j hj
    obtain ⟨a, rfl⟩ := (f j).mp hj
    induction addresses_connected r M.copy.connected a with
    | refl => exact Relation.ReflTransGen.refl
    | @tail x y _ step ih =>
      apply (ih (hit x)).tail
      refine ⟨hit x, hit y, touch _ _ ?_⟩
      obtain ⟨b,hx,hy⟩ := step
      refine ⟨M.vertex b, ?_, ?_⟩
      · rw [← M.left, ← M.right]
        exact hx.imp (congrArg M.vertex) (congrArg M.vertex)
      · rw [← M.left, ← M.right]
        exact hy.imp (congrArg M.vertex) (congrArg M.vertex)

end Model

#print axioms Model.marked
#print axioms Model.kept
#print axioms Model.incident
#print axioms Model.sparse

end Andreev.Marked
