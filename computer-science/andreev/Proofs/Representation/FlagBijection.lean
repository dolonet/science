import OffsetSpec

namespace Andreev.Bit

open Polynomial

def flagInput {n : ℕ} (b : Fin n → Bool) : Fin (n+1) → Bool :=
  Fin.cons true b

theorem flagInput_word {n : ℕ} (b : Fin n → Bool) :
    List.ofFn (flagInput b) = true :: List.ofFn b := by
  simp [List.ofFn_succ,flagInput]

variable {p : Polynomial ℕ} {R : BitRelation}

theorem flagged_zero (p : Polynomial ℕ) (R : BitRelation) (x : List Bool) :
    flagged p R x (List.ofFn (zeroAssignment (p.eval x.length+1))) :=
  Or.inl (List.ofFn_const _ _)

theorem flagged_nonzero (p : Polynomial ℕ) (R : BitRelation) (x : List Bool)
    (b : Fin (p.eval x.length+1) → Bool) :
    flagged p R x (List.ofFn b) ∧ b ≠ zeroAssignment _ ↔
      ∃ w : Fin (p.eval x.length) → Bool, b = flagInput w ∧ R x (List.ofFn w) := by
  constructor
  · rintro ⟨eq|⟨v,hv,hr⟩,hne⟩
    · exact (hne (List.ofFn_injective (eq.trans (List.ofFn_const _ false).symm))).elim
    · rw [List.ofFn_succ,List.cons.injEq] at hv
      refine ⟨fun i => b i.succ,List.ofFn_injective ?_,hv.2.symm ▸ hr⟩
      rw [flagInput_word,List.ofFn_succ b,hv.1]
  · rintro ⟨w,rfl,hw⟩
    refine ⟨Or.inr ⟨_,flagInput_word w,hw⟩,?_⟩
    intro he
    have := congrFun he 0
    simp [flagInput,zeroAssignment] at this

/-- Deleting the single distinguished accepting input recovers exactly
the witnesses of the original verifier at the prescribed length. -/
noncomputable def flagEquiv {x : List Bool} {P : (Fin (p.eval x.length+1) → Bool) → Prop}
    (h : ∀ b, P b ↔ flagged p R x (List.ofFn b)) :
    {a : {a // P a} // a.val ≠ zeroAssignment _} ≃
      {w : Fin (p.eval x.length) → Bool // R x (List.ofFn w)} := by
  let send (w : {w : Fin (p.eval x.length) → Bool // R x (List.ofFn w)}) :
      {a : {a // P a} // a.val ≠ zeroAssignment _} :=
    let hw := (flagged_nonzero p R x (flagInput w.val)).mpr ⟨w.val,rfl,w.property⟩
    ⟨⟨flagInput w.val,(h _).mpr hw.1⟩,hw.2⟩
  refine (Equiv.ofBijective send ⟨?_,?_⟩).symm
  · intro a b he
    have eq : flagInput a.val = flagInput b.val := congrArg (fun w => w.val.val) he
    apply Subtype.ext
    funext j
    simpa [flagInput] using congrFun eq j.succ
  · intro a
    obtain ⟨w,hw,hr⟩ := (flagged_nonzero p R x a.val.val).mp
      ⟨(h _).mp a.val.property,a.property⟩
    exact ⟨⟨w,hr⟩,Subtype.ext (Subtype.ext hw.symm)⟩

#print axioms flagInput_word
#print axioms flagged_zero
#print axioms flagged_nonzero
#print axioms flagEquiv

end Andreev.Bit
