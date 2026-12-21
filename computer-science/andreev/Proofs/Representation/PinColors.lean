import Pins

namespace Andreev.Trace

open Andreev.Network

variable {V E I Y : Type} [AddCommGroup Y] [DecidableEq Y]

/-- Translating the encoded palette puts the first pin at zero and preserves inequality. -/
theorem exact_pin_colors (H : Graph V E I) (enc : ZMod 3 ↪ Y) :
    ∃ e : {f // H.Passes f} ≃ {g // VecPass (pinGraph H) (pinTest H enc) g},
      (∀ f v, (e f).val v = enc (f.val v) - enc 0) ∧
      (∀ f i, decide ((e f).val (H.dst i) ≠ (e f).val (H.src i)) = H.hit f.val i) := by
  let color : ZMod 3 → Y := fun a => enc a - enc 0
  have color_zero : color 0 = 0 := sub_self _
  have color_injective : Function.Injective color := by
    intro a b h
    exact enc.injective (sub_left_inj.mp h)
  have read_hit (f : V → ZMod 3) (e : E) :
      decide (color (f (H.dst e)) ≠ color (f (H.src e))) = H.hit f e := by
    unfold Graph.hit
    congr 1
    exact propext (not_congr color_injective.eq_iff)
  have read_difference (a b : Y) : decide (a - b ≠ 0) = decide (a ≠ b) := by
    congr 1
    exact propext (not_congr sub_eq_zero)
  let encode : {f // H.Passes f} → {g // VecPass (pinGraph H) (pinTest H enc) g} :=
    fun f => ⟨color ∘ f.val, by
      refine ⟨?_, ?_⟩
      · change color (f.val (H.src H.anchor)) = 0
        rw [f.property.1, color_zero]
      · rintro (e | v)
        · change H.tests e (decide (color (f.val (H.dst e)) - color (f.val (H.src e)) ≠ 0)) ∧
              (e = H.anchor →
                color (f.val (H.dst e)) - color (f.val (H.src e)) = color 1)
          refine ⟨?_, ?_⟩
          · rw [read_difference, read_hit]
            exact f.property.2.2 e
          · rintro rfl
            rw [f.property.1, f.property.2.1, color_zero, sub_zero]
        · change ∃ a, color (f.val v.val) - color (f.val (H.src H.anchor)) = color a
          exact ⟨f.val v.val, by rw [f.property.1, color_zero, sub_zero]⟩⟩
  have encode_injective : Function.Injective encode := by
    intro a b h
    apply Subtype.ext
    funext v
    exact color_injective (congrArg (fun g => g.val v) h)
  have encode_surjective : Function.Surjective encode := by
    classical
    intro g
    have first_pin : g.val (H.src H.anchor) = 0 := g.property.1
    have palette (v : V) : ∃ a, g.val v = color a := by
      by_cases h : H.src H.anchor = v
      · exact ⟨0, by rw [← h, first_pin, color_zero]⟩
      · have hv := g.property.2 (.inr ⟨v, h⟩)
        change ∃ a, g.val v - g.val (H.src H.anchor) = color a at hv
        simpa only [first_pin, sub_zero] using hv
    let f : V → ZMod 3 := fun v => Classical.choose (palette v)
    have decode (v : V) : g.val v = color (f v) := Classical.choose_spec (palette v)
    have first_color : f (H.src H.anchor) = 0 := by
      apply color_injective
      rw [← decode, first_pin, color_zero]
    have second_color : f (H.dst H.anchor) = 1 := by
      have ha := (g.property.2 (.inl H.anchor)).2 rfl
      change g.val (H.dst H.anchor) - g.val (H.src H.anchor) = color 1 at ha
      rw [first_pin, sub_zero, decode] at ha
      exact color_injective ha
    have tests (e : E) : H.tests e (H.hit f e) := by
      have he := (g.property.2 (.inl e)).1
      change H.tests e (decide (g.val (H.dst e) - g.val (H.src e) ≠ 0)) at he
      rw [read_difference, decode (H.dst e), decode (H.src e), read_hit] at he
      exact he
    refine ⟨⟨f, first_color, second_color, tests⟩, Subtype.ext ?_⟩
    exact funext fun v => (decode v).symm
  exact ⟨Equiv.ofBijective encode ⟨encode_injective, encode_surjective⟩,
    fun _ _ => rfl, fun f i => read_hit f.val i⟩

/-- The palette translation preserves the inequality test at every edge. -/
theorem pin_colors (H : Graph V E I) (enc : ZMod 3 ↪ Y) :
    ∃ e : {f // H.Passes f} ≃ {g // VecPass (pinGraph H) (pinTest H enc) g},
      ∀ f i, decide ((e f).val (H.dst i) ≠ (e f).val (H.src i)) = H.hit f.val i := by
  obtain ⟨e, _, hhit⟩ := exact_pin_colors H enc
  exact ⟨e, hhit⟩

/-- A finite type with at least three elements can encode the three colors. -/
theorem nonempty_color_embedding (Y : Type) [Fintype Y] (h : 3 ≤ Fintype.card Y) :
    Nonempty (ZMod 3 ↪ Y) := by
  classical
  have hcard : Fintype.card (ZMod 3) ≤ Fintype.card Y := by
    simpa only [ZMod.card] using h
  exact Function.Embedding.nonempty_of_card_le hcard

/-- At most one extra edge is added for each vertex. -/
theorem pin_edges_card_le (H : Graph V E I) [Fintype V] [Fintype E] [Fintype (Edges H)] :
    Fintype.card (Edges H) ≤ Fintype.card E + Fintype.card V := by
  let emb : Edges H ↪ E ⊕ V :=
    Function.Embedding.sumMap (Function.Embedding.refl E)
      ⟨Subtype.val, fun _ _ h => Subtype.ext h⟩
  simpa only [Fintype.card_sum] using Fintype.card_le_of_embedding emb

#print axioms pin_colors
#print axioms exact_pin_colors
#print axioms nonempty_color_embedding
#print axioms pin_edges_card_le

end Andreev.Trace
