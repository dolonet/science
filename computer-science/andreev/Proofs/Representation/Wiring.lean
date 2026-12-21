import CompareGraph

namespace Andreev.Network

variable {W G I : Type}

/-- Reference triangle, bit-domain edges, wire tests, input readouts, and NAND edges. -/
abbrev Edges (W G I : Type) := Fin 3 ⊕ W ⊕ W ⊕ I ⊕ (G × Fin 11)

private abbrev ref (i : Fin 3) : Vert W G := .inl i
private abbrev wire (w : W) : Vert W G := .inr (.inl w)
private abbrev gateVert (g : G) (i : Fin 4) : Vert W G := .inr (.inr (g,i))

private abbrev triangle (i : Fin 3) : Edges W G I := .inl i
private abbrev domain (w : W) : Edges W G I := .inr (.inl w)
private abbrev wireTest (w : W) : Edges W G I := .inr (.inr (.inl w))
private abbrev readout (i : I) : Edges W G I := .inr (.inr (.inr (.inl i)))
private abbrev gateEdge (g : G) (i : Fin 11) : Edges W G I := .inr (.inr (.inr (.inr (g,i))))

private def gateEnds (N : Net W G I) (g : G) (i : Fin 11) : Vert W G × Vert W G :=
  match i.val with
  | 0 => (ref 2, gateVert g 0)
  | 1 => (ref 0, gateVert g 1)
  | 2 => (ref 1, gateVert g 2)
  | 3 => (gateVert g 2, wire (N.right g))
  | 4 => (gateVert g 1, gateVert g 2)
  | 5 => (wire (N.right g), gateVert g 1)
  | 6 => (gateVert g 0, gateVert g 1)
  | 7 => (gateVert g 3, gateVert g 0)
  | 8 => (gateVert g 1, gateVert g 3)
  | 9 => (gateVert g 0, wire (N.dest g))
  | _ => (wire (N.left g), gateVert g 3)

private def ends (N : Net W G I) : Edges W G I → Vert W G × Vert W G
  | .inl i =>
    match i.val with
    | 0 => (ref 0, ref 1)
    | 1 => (ref 0, ref 2)
    | _ => (ref 1, ref 2)
  | .inr (.inl w) => (ref 2, wire w)
  | .inr (.inr (.inl w)) => (ref 0, wire w)
  | .inr (.inr (.inr (.inl i))) => (ref 0, wire (N.input i))
  | .inr (.inr (.inr (.inr (g,i)))) => gateEnds N g i

private def tests (N : Net W G I) : Edges W G I → Bool → Prop
  | .inr (.inr (.inl w)), b => N.allowed w b
  | .inr (.inr (.inr (.inl _))), _ => True
  | _, b => b = true

private theorem ends_loopless (N : Net W G I) (e : Edges W G I) :
    (ends N e).1 ≠ (ends N e).2 := by
  rcases e with i | w | w | i | ⟨g,i⟩
  · fin_cases i <;> simp [ends, Fin.val_fin_lt]
  · simp [ends]
  · simp [ends]
  · simp [ends]
  · fin_cases i <;> simp [ends, gateEnds, Fin.val_fin_lt]

private theorem ends_connected (N : Net W G I) (v : Vert W G) :
    Relation.ReflTransGen (DG285.Sign.Adjacent (fun e => (ends N e).1) (fun e => (ends N e).2))
      (ref 0) v := by
  let R := Relation.ReflTransGen
    (DG285.Sign.Adjacent (fun e => (ends N e).1) (fun e => (ends N e).2)) (ref 0)
  have step (e : Edges W G I) (h : R (ends N e).1) : R (ends N e).2 :=
    h.tail ⟨e, Or.inl ⟨rfl, rfl⟩⟩
  have ref0 : R (ref 0) := Relation.ReflTransGen.refl
  have ref1 : R (ref 1) := step (triangle 0) ref0
  have ref2 : R (ref 2) := step (triangle 1) ref0
  rcases v with i | w | ⟨g,i⟩
  · fin_cases i
    · exact ref0
    · exact ref1
    · exact ref2
  · exact step (wireTest w) ref0
  · fin_cases i
    · exact step (gateEdge g 0) ref2
    · exact step (gateEdge g 1) ref0
    · exact step (gateEdge g 2) ref1
    · exact step (gateEdge g 8) (step (gateEdge g 1) ref0)

/-- Realize a NAND network by comparisons of three colors. -/
def wiring (N : Net W G I) : Graph (Vert W G) (Edges W G I) I where
  src e := (ends N e).1
  dst e := (ends N e).2
  anchor := triangle 0
  tests := tests N
  data := ⟨readout, by intro i j h; simpa using h⟩
  loopless := ends_loopless N
  connected := ends_connected N
  away := by intro i h; cases h
  free := by intros; trivial

private theorem reference_color (a : ZMod 3) (h0 : a ≠ 0) (h1 : a ≠ 1) : a = 2 := by
  revert a
  decide

private theorem bit_of_ne_two (a : ZMod 3) (h : a ≠ 2) :
    a = bit (decide (a ≠ 0)) := by
  revert a
  decide

private theorem bit_ne_two (b : Bool) : bit b ≠ 2 := by
  cases b <;> decide

private theorem bit_readout (b : Bool) : decide (bit b ≠ 0) = b := by
  cases b <;> decide

private theorem gatePass_iff (N : Net W G I) (f : Vert W G → ZMod 3) (g : G)
    (h0 : f (ref 0) = 0) (h1 : f (ref 1) = 1) (h2 : f (ref 2) = 2) :
    (∀ i, f (gateEnds N g i).2 ≠ f (gateEnds N g i).1) ↔
      localPass (f (wire (N.left g))) (f (wire (N.right g))) (f (wire (N.dest g)))
        (f (gateVert g 0)) (f (gateVert g 1)) (f (gateVert g 2)) (f (gateVert g 3)) := by
  constructor
  · intro h
    have ha : f (gateVert g 0) ≠ f (ref 2) := h 0
    have hb : f (gateVert g 1) ≠ f (ref 0) := h 1
    have hc : f (gateVert g 2) ≠ f (ref 1) := h 2
    rw [h2] at ha
    rw [h0] at hb
    rw [h1] at hc
    exact ⟨ha, hb, hc, h 3, h 4, h 5, h 6, h 7, h 8, h 9, h 10⟩
  · rintro ⟨ha, hb, hc, hyc, hcb, hby, hba, had, hdb, hza, hdx⟩ i
    rw [← h2] at ha
    rw [← h0] at hb
    rw [← h1] at hc
    fin_cases i <;> assumption

theorem wiring_passes (N : Net W G I) (f : Vert W G → ZMod 3) :
    (wiring N).Passes f ↔ Proper N f := by
  change (f (ref 0) = 0 ∧ f (ref 1) = 1 ∧
    ∀ e, tests N e (decide (f (ends N e).2 ≠ f (ends N e).1))) ↔ Proper N f
  constructor
  · rintro ⟨h0, h1, h⟩
    have h20 : f (ref 2) ≠ f (ref 0) := of_decide_eq_true (h (triangle 1))
    have h21 : f (ref 2) ≠ f (ref 1) := of_decide_eq_true (h (triangle 2))
    rw [h0] at h20
    rw [h1] at h21
    have h2 := reference_color (f (ref 2)) h20 h21
    refine ⟨?_, ?_, ?_⟩
    · intro i
      fin_cases i
      · exact h0
      · exact h1
      · exact h2
    · intro w
      have hw : f (wire w) ≠ f (ref 2) := of_decide_eq_true (h (domain w))
      have ht : N.allowed w (decide (f (wire w) ≠ f (ref 0))) := h (wireTest w)
      rw [h2] at hw
      rw [h0] at ht
      exact ⟨_, bit_of_ne_two _ hw, ht⟩
    · intro g
      apply (gatePass_iff N f g h0 h1 h2).mp
      intro i
      exact of_decide_eq_true (h (gateEdge g i))
  · rintro ⟨href, hwire, hgate⟩
    have h0 : f (ref 0) = 0 := href 0
    have h1 : f (ref 1) = 1 := href 1
    have h2 : f (ref 2) = 2 := href 2
    refine ⟨h0, h1, ?_⟩
    rintro (i | w | w | _ | ⟨g,i⟩)
    · fin_cases i <;> simp [ends, tests, h0, h1, h2, Fin.val_fin_lt] <;> decide
    · obtain ⟨b, hb, _⟩ := hwire w
      change decide (f (wire w) ≠ f (ref 2)) = true
      rw [hb, h2]
      exact decide_eq_true (bit_ne_two b)
    · obtain ⟨b, hb, allowed⟩ := hwire w
      change N.allowed w (decide (f (wire w) ≠ f (ref 0)))
      rwa [hb, h0, bit_readout]
    · trivial
    · exact decide_eq_true ((gatePass_iff N f g h0 h1 h2).mpr (hgate g) i)

theorem wiring_hit (N : Net W G I) (f : Vert W G → ZMod 3) (i : I) :
    (wiring N).hit f ((wiring N).data i) = decide (f (.inr (.inl (N.input i))) ≠ f (.inl 0)) :=
  rfl

theorem wiring_size (_N : Net W G I) [Fintype W] [Fintype G] [Fintype I] :
    Fintype.card (Vert W G) + Fintype.card (Edges W G I) ≤
      20 * (Fintype.card W + Fintype.card G + Fintype.card I + 1) := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  omega

#print axioms wiring
#print axioms wiring_passes
#print axioms wiring_hit
#print axioms wiring_size

end Andreev.Network
