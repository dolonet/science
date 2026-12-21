import OrbitPool

namespace Andreev.Subfield

open Function

structure Extension (F K : Type) [Field F] [Field K] [Algebra F K]
    [Fintype F] [Fintype K] (r : ℕ) where
  length : 2 ≤ r
  card : Fintype.card K = Fintype.card F ^ r
  σ : K ≃ₐ[F] K
  frob : ∀ t, σ t = t ^ Fintype.card F

variable {F K : Type} [Field F] [Field K] [Algebra F K] [Fintype F] [Fintype K] {r : ℕ}

theorem extension (hr : 2 ≤ r) (card : Fintype.card K = Fintype.card F ^ r) :
    Nonempty (Extension F K r) := by
  obtain ⟨s,h,fix,_⟩ := Andreev.PowerDescent.exists_cardFrobenius (algebraMap F K)
  let a : K →ₐ[F] K := { s with commutes' := fun x => DFunLike.congr_fun fix x }
  have bij : Bijective a := ⟨a.injective, Finite.surjective_of_injective a.injective⟩
  exact ⟨hr,card,AlgEquiv.ofBijective a bij,h⟩

variable (q : Extension F K r)

theorem Extension.fixed {x : K} : q.σ x = x ↔ ∃ a : F, algebraMap F K a = x := by
  refine ⟨fun h => Andreev.PowerDescent.exists_preimage_of_pow_card_eq
    (algebraMap F K) ((q.frob x).symm.trans h),?_⟩
  rintro ⟨a,rfl⟩
  exact q.σ.commutes a

theorem Extension.iter (i : ℕ) (x : K) :
    q.σ^[i] x = x ^ (Fintype.card F ^ i) := by
  induction i with
  | zero => simp
  | succ i ih => rw [iterate_succ_apply', q.frob, ih, ← pow_mul, pow_succ]

theorem Extension.cycle (x : K) : q.σ^[r] x = x := by
  rw [q.iter, ← q.card, FiniteField.pow_card]

def Extension.Full (x : K) : Prop :=
  Injective fun i : Fin r => q.σ^[i.val] x

theorem Extension.Full.moved {q : Extension F K r} {x : K} (full : q.Full x) :
    q.σ x ≠ x := by
  intro eq
  have two := q.length
  have e : (⟨1,by omega⟩ : Fin r) = ⟨0,by omega⟩ := full eq
  exact Nat.one_ne_zero (congrArg Fin.val e)

theorem Extension.Full.outside {q : Extension F K r} {x : K} (full : q.Full x) (y : F) :
    x ≠ algebraMap F K y := fun e => full.moved (q.fixed.mpr ⟨y,e.symm⟩)

#print axioms extension
#print axioms Extension.fixed
#print axioms Extension.iter
#print axioms Extension.cycle
#print axioms Extension.Full.moved
#print axioms Extension.Full.outside

end Andreev.Subfield
