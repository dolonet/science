import ReadStorage
import BuildStorage
import KeepPadding

namespace Andreev.Trace

open Polynomial

/-- Store a tuple of prime-field digits, read a prescribed linear combination
at each address, and recover the same tuple from any fitting polynomial. -/
theorem digit_table {K T I Y : Type} [Field K] [Fintype K] [Fintype T] [Nonempty T]
    [Fintype I] [Nonempty I] [AddCommGroup Y] {p h k : ℕ} [Fact p.Prime] [CharP K p]
    [Algebra (ZMod p) K] [Module (ZMod p) Y]
    (x : T → K) (hx : Function.Injective x) (Q W : I → K[X])
    (hmon : ∀ i, (Q i).Monic) (hir : ∀ i, Irreducible (Q i))
    (hd : ∀ i, (Q i).natDegree = 3) (hin : Function.Injective Q)
    (hw : ∀ i, W i ≠ 0 ∧ (W i).natDegree < 3) (hn : ∀ i t, (Q i).eval (x t) ≠ 0)
    (η ℓ : K →ₗ[ZMod p] Y) (he : ∀ z, η (z^p-z) = ℓ z)
    (hq : Fintype.card K = p^h) (hh : 2 ≤ h)
    (hc : 3 * Fintype.card I + Fintype.card T ≤ p^((h-1)/2))
    (hk : (p-1) * (3 * Fintype.card I + Fintype.card T) ≤ k+1)
    (hroom : h * ((p-1) * (3 * Fintype.card I + Fintype.card T)) + Fintype.card T + k ≤
      Fintype.card K) :
    ∃ (S : K → Set K) (read : T → K → Y)
      (e : (I → ZMod p) ≃ {P : K[X] // P.natDegree ≤ k ∧ ∀ z, P.eval z ∈ S z}),
      ∀ a t, read t ((e a).val.eval (x t)) =
        ∑ i, a i • ℓ ((W i).eval (x t) / (Q i).eval (x t)) := by
  obtain ⟨B,M,C,st,hC,hM,hB⟩ := build_storage x hx Q W hmon hir hd hin hw hn
  let D := (p-1)*C.natDegree - 1
  have hpos : 0 < (p-1)*C.natDegree := by
    rw [st.cdeg]
    exact Nat.mul_pos (Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt)
      (Nat.add_pos_right _ Fintype.card_pos)
  have heq : D+1 = (p-1)*C.natDegree := Nat.sub_add_cancel hpos
  obtain ⟨e,he'⟩ := st.code_equiv Fintype.card_pos hq hh (by rwa [st.cdeg]) heq
  rw [st.cdeg] at heq
  obtain ⟨S,scale,pad,back⟩ := keep_padding (k := k) (D := D) hq C M x
    (by omega) (by rw [heq]; exact Nat.le_sub_of_add_le hroom)
    ((Nat.le_add_left _ _).trans hroom)
  refine ⟨S,fun t z => η ((z / scale t) / M.eval (x t)^(p-1)), e.trans pad,?_⟩
  intro a t
  simp only [Equiv.trans_apply,back]
  exact read_storage x Q W B M C hC hM hB η ℓ he a _ (he' a) t

#print axioms digit_table

end Andreev.Trace
