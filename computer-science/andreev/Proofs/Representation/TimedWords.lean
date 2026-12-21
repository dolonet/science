import CandidateTest

namespace Andreev.Bit

open Andreev.Word

variable {F : Type} [Field F]

structure ShortFamily (F : Type) [Field F] (L : ℕ) where
  c : F
  w : F → List Bool
  nz : c ≠ 0
  sixth : c ^ 6 ≠ 1
  bound : ∀ i, (w i).length ≤ 34*L
  distinct : Function.Injective (fun i => walk c (w i))

noncomputable def codeAt (e : Numbering F) {L : ℕ} {c : F}
    (h : enoughCodes e L c) (i : F) : {z // freshCode e L c z} :=
  ((candidateNum e L).subtype (freshCode e L c)).elem (Fin.castLE h.2 (e.rank i))

noncomputable def takeCodes (e : Numbering F) {L : ℕ} {c : F}
    (h : enoughCodes e L c) : ShortFamily F L where
  c := c
  w i := candidateCode e L (codeAt e h i).val
  nz := h.1.1
  sixth := h.1.2
  bound _ := candidate_length _ _ _
  distinct := by
    intro i j he
    have eq : codeAt e h i = codeAt e h j :=
      (candidateNum e L).novel_injective (actionCode e L c) he
    have same := ((candidateNum e L).subtype (freshCode e L c)).elem.injective eq
    have hv := congrArg Fin.val same
    exact e.elem.symm.injective (Fin.ext hv)

universe u

variable {I : Type u} {A : Type} [Fintype A] {x : I → List A}
  {K : I → Type} [∀ i, Field (K i)] {e : ∀ i, Numbering (K i)}
  {L : I → ℕ} {c : ∀ i, K i}

theorem FieldTime.takeWords (field : FieldTime x e)
    (len : WordTime x (fun i => marks (L i))) (hc : ValueTime x e c)
    (h : ∀ i, enoughCodes (e i) (L i) (c i)) :
    WordsTime x e (fun i => (takeCodes (e i) (h i)).w) := by
  have fresh := field.freshCodes len hc
  have size := len.candidateSize field.size
  intro J B _ y s a env ha
  have rank : ValueTime y (fun j => (candidateNum (e (s j)) (L (s j))).subtype
      (freshCode (e (s j)) (L (s j)) (c (s j))))
      (fun j => codeAt (e (s j)) (h (s j)) (a j)) := by
    refine ha.congr (fun _ => rfl) ?_
    intro j
    simp [codeAt, Numbering.rank]
  have code := (fresh.pull s env).subtypeVal (size.pull s env) rank
  exact len.candidateWords e J s _ env code

/-- Choose one common coefficient and the first q distinct actions in the
candidate order. Equality of actions is checked at every projective point. -/
theorem FieldTime.shortFamily [∀ i, Fintype (K i)] (field : FieldTime x e)
    (len : WordTime x (fun i => marks (L i))) (hl : ∀ i, 1 ≤ L i)
    (hlen : ∀ i, Fintype.card (K i) ≤ 2^L i)
    (hq : ∀ i, 2 + 4*(10*L i)^2 ≤ Fintype.card (K i)) :
    ∃ t : ∀ i, ShortFamily (K i) (L i), ValueTime x e (fun i => (t i).c) ∧
      WordsTime x e (fun i => (t i).w) := by
  have ex (i : I) := exists_enoughCodes (e i) (hl i) (hlen i) (hq i)
  have hc := (field.enoughCodesTest len).first field.size ex
  have ok (i : I) := (e i).first_spec (enoughCodes (e i) (L i)) (ex i)
  exact ⟨fun i => takeCodes (e i) (ok i),hc,field.takeWords len hc ok⟩

#print axioms ShortFamily
#print axioms codeAt
#print axioms takeCodes
#print axioms FieldTime.takeWords
#print axioms FieldTime.shortFamily

end Andreev.Bit
