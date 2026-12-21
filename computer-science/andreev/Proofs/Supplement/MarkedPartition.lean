import CopyConnected

namespace Andreev.Marked

open Andreev.Network

private def copyStep {V E I B T : Type} {H : Graph V E I}
    {u v : T → B} (M : CopyMap H u v) (x y : B) : Prop :=
  ∃ t, t ∉ Set.range M.place ∧
    ((u t = x ∧ v t = y) ∨ (v t = x ∧ u t = y))

theorem same_owner_iff {V E I B T : Type} {H : Graph V E I}
    {u v : T → B} (M : CopyMap H u v) (x y : B) :
    M.owner x = M.owner y ↔ Relation.ReflTransGen (copyStep M) x y := by
  constructor
  · intro h
    let P := Relation.ReflTransGen (copyStep M) x
    have move (t : T) (ht : t ∉ Set.range M.place) : P (u t) ↔ P (v t) :=
      ⟨fun p => p.tail ⟨t, ht, Or.inl ⟨rfl,rfl⟩⟩,
       fun p => p.tail ⟨t, ht, Or.inr ⟨rfl,rfl⟩⟩⟩
    exact M.propagate P move x y h Relation.ReflTransGen.refl
  · intro path
    induction path with
    | refl => rfl
    | tail _ step ih =>
      rcases step with ⟨t, ht, ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
      · exact ih.trans (M.same t ht)
      · exact ih.trans (M.same t ht).symm

theorem same_copy_partition {V V' E E' I I' B T : Type}
    {H : Graph V E I} {H' : Graph V' E' I'} {u v : T → B}
    (M : CopyMap H u v) (M' : CopyMap H' u v)
    (kept : Set.range M.place = Set.range M'.place) (x y : B) :
    M.owner x = M.owner y ↔ M'.owner x = M'.owner y := by
  constructor
  · intro h
    apply M.propagate (fun w => M'.owner x = M'.owner w) _ x y h rfl
    intro t ht
    have hc : t ∉ Set.range M'.place := by rwa [← kept]
    change M'.owner x = M'.owner (u t) ↔ M'.owner x = M'.owner (v t)
    rw [M'.same t hc]
  · intro h
    apply M'.propagate (fun w => M.owner x = M.owner w) _ x y h rfl
    intro t ht
    have hc : t ∉ Set.range M.place := by rwa [kept]
    change M.owner x = M.owner (u t) ↔ M.owner x = M.owner (v t)
    rw [M.same t hc]

theorem same_marks_isomorphic {V V' E E' I I' B T : Type}
    {H : Graph V E I} {H' : Graph V' E' I'} {u v : T → B}
    (M : CopyMap H u v) (M' : CopyMap H' u v)
    (kept : Set.range M.place = Set.range M'.place) :
    ∃ (f : V ≃ V') (g : E ≃ E'), ∀ e,
      (f (H.src e) = H'.src (g e) ∧ f (H.dst e) = H'.dst (g e)) ∨
      (f (H.src e) = H'.dst (g e) ∧ f (H.dst e) = H'.src (g e)) := by
  classical
  let pick (z : V) := Classical.choose (M.covers z)
  have pick_spec (z : V) : M.owner (pick z) = z := Classical.choose_spec (M.covers z)
  let f (z : V) := M'.owner (pick z)
  have f_owner (x : B) : f (M.owner x) = M'.owner x :=
    (same_copy_partition M M' kept (pick (M.owner x)) x).mp (pick_spec (M.owner x))
  have f_bij : Function.Bijective f := by
    constructor
    · intro a b hab
      have hh := (same_copy_partition M M' kept (pick a) (pick b)).mpr hab
      exact (pick_spec a).symm.trans (hh.trans (pick_spec b))
    · intro z
      obtain ⟨x, hx⟩ := M'.covers z
      exact ⟨M.owner x, (f_owner x).trans hx⟩
  have paired (e : E) : ∃ t : E', M'.place t = M.place e := by
    rw [← Set.mem_range, ← kept]
    exact ⟨e, rfl⟩
  let g (e : E) := Classical.choose (paired e)
  have g_place (e : E) : M'.place (g e) = M.place e := Classical.choose_spec (paired e)
  have g_bij : Function.Bijective g := by
    constructor
    · intro e₁ e₂ he
      apply M.place.injective
      rw [← g_place e₁, ← g_place e₂, he]
    · intro t
      have ht : M'.place t ∈ Set.range M.place := by rw [kept]; exact ⟨t, rfl⟩
      obtain ⟨e, he⟩ := ht
      exact ⟨e, M'.place.injective ((g_place e).trans he)⟩
  refine ⟨Equiv.ofBijective f f_bij, Equiv.ofBijective g g_bij, ?_⟩
  intro e
  change (f (H.src e) = H'.src (g e) ∧ f (H.dst e) = H'.dst (g e)) ∨
      (f (H.src e) = H'.dst (g e) ∧ f (H.dst e) = H'.src (g e))
  have htarget := M'.ends (g e)
  rw [g_place] at htarget
  rw [← f_owner, ← f_owner] at htarget
  rcases M.ends e with ⟨hs, hd⟩ | ⟨hd, hs⟩
  · simpa only [hs, hd] using htarget
  · rcases htarget with ⟨a, b⟩ | ⟨a, b⟩
    · exact Or.inr ⟨hs ▸ b, hd ▸ a⟩
    · exact Or.inl ⟨hs ▸ b, hd ▸ a⟩

#print axioms same_owner_iff
#print axioms same_copy_partition
#print axioms same_marks_isomorphic

end Andreev.Marked
