import PaperLinearLabels

namespace Andreev.Bit.PaperLinear

open Polynomial Andreev.Trace DG285.Membership.FieldInput

namespace Input

variable (i : Input)

noncomputable def cutoff : ℕ := (i.p - 1) * i.degree - 1

theorem cutoff_succ : i.cutoff + 1 = (i.p - 1) * i.degree := by
  apply Nat.sub_add_cancel
  have hp := Nat.sub_pos_of_lt i.hp.out.one_lt
  have hc : 0 < i.degree := by
    unfold degree
    exact Nat.add_pos_right _ i.rows_pos
  exact Nat.mul_pos hp hc

theorem valid_iff :
    i.Valid ↔ i.degree ≤ i.p ^ ((i.h - 1) / 2) ∧
      i.cutoff ≤ i.k ∧ i.h * (i.cutoff + 1) + i.m ≤ i.q - i.k := by
  unfold Valid
  rw [cutoff_succ]
  have he := i.cutoff_succ
  constructor
  · rintro ⟨hc, hk, hr⟩
    refine ⟨hc, by omega, ?_⟩
    exact Nat.le_sub_of_add_le hr
  · rintro ⟨hc, hk, hr⟩
    have hm := i.rows_pos
    have hpos : 0 < i.h * ((i.p - 1) * i.degree) + i.m := Nat.add_pos_right _ hm
    have hkq : i.k ≤ i.q := by omega
    exact ⟨hc, by omega, Nat.add_le_of_le_sub hkq hr⟩

end Input

/-- Validity is a mathematical promise on the explicitly serialized data. -/
abbrev Request := {i : Input // i.Valid}

namespace Request

noncomputable abbrev word (r : Request) := r.val.word

abbrev Table (r : Request) := WideTable r.val.address r.val.space r.val.k

theorem construction :
    ∃ w : ∀ r : Request, r.Table,
      WideTableTime word (fun r => r.val.number)
        (fun r => Numbering.fin r.val.m) (fun r => r.val.primeNumber) w := by
  let s : Request → Input := Subtype.val
  have parsed := WordTime.self word
  have wordEnv : WordTime word (fun r => (s r).word) := parsed
  have field : FieldTime word (fun r : Request => r.val.number) :=
    Input.fieldTime.pull s wordEnv
  have prime : FieldTime word (fun r : Request => r.val.primeNumber) :=
    Input.primeTime.pull s wordEnv
  have base : WordTime word (fun r => marks r.val.p) := prime.size
  have dim : WordTime word (fun r => marks r.val.h) := parsed.left.right.left
  have order : WordTime word (fun r => marks r.val.q) := field.size
  have cap : WordTime word (fun r => marks r.val.k) := parsed.right.left.right
  have rows : SizeTime word (fun r => Numbering.fin r.val.m) := parsed.right.right.left.right
  have width : WordTime word (fun r => marks r.val.u) := parsed.right.right.left.left
  have left : ValueTime word (fun r => r.val.number) (fun r => r.val.leftRows.a) :=
    parsed.right.right.right.left
  have right : ValueTime word (fun r => r.val.number) (fun r => r.val.rightRows.a) :=
    parsed.right.right.right.right.left
  let coord (r : Request) : r.val.K ≃ₗ[ZMod r.val.p] (Fin r.val.h → ZMod r.val.p) :=
    (AdjoinRoot.powerBasisAux' r.val.monic).equivFun
  have coords : MatrixTime word (fun r => r.val.number) (fun r => Numbering.fin r.val.h)
      (fun r => r.val.primeNumber) (fun r a j => coord r a j) :=
    colorCoordinates (x := word) (p := fun r => r.val.p) (f := fun r => r.val.f)
      (fun r => r.val.monic) base dim order
  exact FieldTime.wideTable (I := Request) (x := word) (K := fun r => r.val.K)
    (p := fun r => r.val.p) (h := fun r => r.val.h) (u := fun r => r.val.u)
    (c := fun r => r.val.degree) field prime base dim (field.primeEmbed base) coord coords
    cap rows (Input.addressTime.pull s wordEnv) (fun r => r.val.address_inj)
    (fun r => r.val.leftRows) (fun r => r.val.rightRows) left right
    (fun r => r.val.order_card) width (fun r => r.val.width_pos) (fun r => r.val.width_lt)
    (fun r => by simp only [Input.degree, Input.space, Fintype.card_fin])
    (fun r => r.property.1) (fun r => r.property.2.1)
    (fun r => by simpa only [Fintype.card_fin, Input.order_card] using r.property.2.2)

end Request

#print axioms Input.valid_iff
#print axioms Request.construction

end Andreev.Bit.PaperLinear
