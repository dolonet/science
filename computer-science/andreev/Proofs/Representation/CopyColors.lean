import CopyMap

namespace Andreev.Network

variable {V E I B T : Type} {H : Graph V E I} {u v : T → B}

namespace CopyMap

private theorem lift_hit (M : CopyMap H u v) (f : V → ZMod 3) (e : E) :
    decide ((f ∘ M.owner) (v (M.place e)) ≠ (f ∘ M.owner) (u (M.place e))) =
      H.hit f e := by
  rcases M.ends e with ⟨hl, hr⟩ | ⟨hl, hr⟩
  · simp only [Function.comp_apply, Graph.hit, hl, hr]
  · simp only [Function.comp_apply, Graph.hit, hl, hr]
    by_cases h : f (H.src e) = f (H.dst e)
    · simp [h]
    · simp [h, Ne.symm h]

private theorem lift_tests (M : CopyMap H u v) (f : V → ZMod 3) :
    (∀ t, M.test t (decide ((f ∘ M.owner) (v t) ≠ (f ∘ M.owner) (u t)))) ↔
      (∀ e, H.tests e (H.hit f e)) := by
  constructor
  · intro h e
    simpa only [M.lift_hit] using (h (M.place e)).1 e rfl
  · intro h t
    constructor
    · intro e he
      subst t
      rw [M.lift_hit]
      exact h e
    · intro ht
      simp [Function.comp_apply, M.same t ht]

/-- The color prescribed at the left endpoint of the physical anchor. -/
def pinL (M : CopyMap H u v) [DecidableEq V] : ZMod 3 :=
  if M.owner (u (M.place H.anchor)) = H.src H.anchor then 0 else 1

/-- The color prescribed at the right endpoint of the physical anchor. -/
def pinR (M : CopyMap H u v) [DecidableEq V] : ZMod 3 :=
  if M.owner (u (M.place H.anchor)) = H.src H.anchor then 1 else 0

private theorem anchor_colors (M : CopyMap H u v) [DecidableEq V] :
    M.pinL ≠ M.pinR ∧
      ∀ f : V → ZMod 3, (f ∘ M.owner) (u (M.place H.anchor)) = M.pinL ∧
        (f ∘ M.owner) (v (M.place H.anchor)) = M.pinR ↔
        f (H.src H.anchor) = 0 ∧ f (H.dst H.anchor) = 1 := by
  rcases M.ends H.anchor with ⟨hl, hr⟩ | ⟨hl, hr⟩
  · have hL : M.pinL = 0 := if_pos hl
    have hR : M.pinR = 1 := if_pos hl
    refine ⟨?_, fun f => ?_⟩
    · rw [hL, hR]
      decide
    · simp only [Function.comp_apply, hl, hr, hL, hR]
  · have hne := hl.trans_ne (Ne.symm (H.loopless H.anchor))
    have hL : M.pinL = 1 := if_neg hne
    have hR : M.pinR = 0 := if_neg hne
    refine ⟨?_, fun f => ?_⟩
    · rw [hL, hR]
      decide
    · simp only [Function.comp_apply, hl, hr, hL, hR, and_comm]

private theorem fiber_constant (M : CopyMap H u v) {a b : ZMod 3} {g : B → ZMod 3}
    (hg : M.Passes a b g) {x y : B} (hxy : M.owner x = M.owner y) : g x = g y := by
  apply M.propagate (fun w => g x = g w) _ x y hxy rfl
  intro t ht
  have hd := (hg.2.2 t).2 ht
  have he : g (v t) = g (u t) := by
    by_contra hne
    simp only [decide_eq_true hne, Bool.true_eq_false] at hd
  change (g x = g (u t)) ↔ (g x = g (v t))
  rw [he]

/-- Copying each source color to its fiber preserves the physical tests and anchor pins. -/
theorem orientedEquiv (M : CopyMap H u v) [DecidableEq V] :
    M.pinL ≠ M.pinR ∧
      ∃ e : {f // H.Passes f} ≃ {g // M.Passes M.pinL M.pinR g},
        (∀ f, (e f).val = f.val ∘ M.owner) ∧
          (∀ f i, decide ((e f).val (v (M.place i)) ≠ (e f).val (u (M.place i))) =
            H.hit f.val i) := by
  obtain ⟨hab, hpin⟩ := M.anchor_colors
  have hpass (f : V → ZMod 3) : M.Passes M.pinL M.pinR (f ∘ M.owner) ↔ H.Passes f := by
    simpa only [CopyMap.Passes, Graph.Passes, and_assoc] using
      and_congr (hpin f) (M.lift_tests f)
  let rep (w : V) : B := (M.covers w).choose
  have hrep (w : V) : M.owner (rep w) = w := (M.covers w).choose_spec
  have reconstruct (g : {g // M.Passes M.pinL M.pinR g}) : (g.val ∘ rep) ∘ M.owner = g.val := by
    funext w
    exact M.fiber_constant g.property (hrep (M.owner w))
  let e : {f // H.Passes f} ≃ {g // M.Passes M.pinL M.pinR g} :=
    { toFun := fun f => ⟨f.val ∘ M.owner, (hpass f.val).2 f.property⟩
      invFun := fun g => ⟨g.val ∘ rep, (hpass _).1 ((reconstruct g).symm ▸ g.property)⟩
      left_inv := fun f => Subtype.ext (funext fun w => congrArg f.val (hrep w))
      right_inv := fun g => Subtype.ext (reconstruct g) }
  exact ⟨hab, e, fun _ => rfl, fun f i => M.lift_hit f.val i⟩

theorem equiv (M : CopyMap H u v) :
    ∃ (a b : ZMod 3), a ≠ b ∧ ∃ e : {f // H.Passes f} ≃ {g // M.Passes a b g},
      ∀ f i, decide ((e f).val (v (M.place i)) ≠ (e f).val (u (M.place i))) =
        H.hit f.val i := by
  classical
  obtain ⟨hab, e, _, hhit⟩ := M.orientedEquiv
  exact ⟨M.pinL, M.pinR, hab, e, hhit⟩

#print axioms Andreev.Network.CopyMap.pinL
#print axioms Andreev.Network.CopyMap.pinR
#print axioms Andreev.Network.CopyMap.orientedEquiv
#print axioms Andreev.Network.CopyMap.equiv

end CopyMap

end Andreev.Network
