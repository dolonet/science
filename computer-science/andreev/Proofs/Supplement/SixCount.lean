import SixDecode
import Mathlib.SetTheory.Cardinal.Finite

namespace Andreev.Six

private theorem half {A : Type} [Fintype A] (f : A → Bool)
    (e : A ≃ A) (he : ∀ a, f (e a) = !(f a)) :
    2 * Nat.card {a // f a = true} = Fintype.card A := by
  let g : {a // f a = true} ≃ {a // ¬ f a = true} :=
    e.subtypeEquiv (fun a => by rw [he];cases f a <;> decide)
  have hc := Fintype.card_congr g
  have hh := Fintype.card_subtype_compl (fun a => f a = true)
  have le := Fintype.card_subtype_le (fun a => f a = true)
  have h : Fintype.card {a // f a = true} = Fintype.card A - Fintype.card {a // f a = true} :=
    hc.trans hh
  rw [Nat.card_eq_fintype_card,two_mul]
  exact (congrArg (· + Fintype.card {a // f a = true}) h).trans (Nat.sub_add_cancel le)

private def flipGate : Gate ≃ Gate :=
  { toFun := fun f x y => !(f x y)
    invFun := fun f x y => !(f x y)
    left_inv := fun f => by funext x y; simp
    right_inv := fun f => by funext x y; simp }

theorem eight (i j x y : Bool) :
    Nat.card {u // shift (phi u) = (i,j) ∧ gate u x y = true} = 8 := by
  have eq : Function.Bijective (fun u : {u // shift (phi u) = (i,j) ∧ gate u x y = true} =>
      (⟨gate u.val,u.property.2⟩ : {f : Gate // f x y = true})) := by
    constructor
    · intro a b h
      apply Subtype.ext
      apply decode_bijective.injective
      exact Prod.ext (a.property.1.trans b.property.1.symm) (congrArg Subtype.val h)
    · intro f
      obtain ⟨u,⟨s,e⟩,_⟩ := all_gates i j f.val
      exact ⟨⟨u,s,by rw [e];exact f.property⟩,Subtype.ext e⟩
  rw [Nat.card_congr (Equiv.ofBijective _ eq)]
  have h := half (fun f : Gate => f x y) flipGate (fun _ => rfl)
  rw [show Fintype.card Gate = 16 by simp [Gate,Fintype.card_fun]] at h
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h

theorem accepted :
    Nat.card {v : Fin 64 × Bool × Bool // gate v.1 v.2.1 v.2.2 = true} = 128 := by
  let d := Equiv.ofBijective decode decode_bijective
  let e := (d.trans (Equiv.prodCongr (Equiv.refl _) flipGate)).trans d.symm
  have hf (u : Fin 64) (x y : Bool) : gate (e u) x y = !(gate u x y) := by
    have eq : d (e u) = (Equiv.prodCongr (Equiv.refl _) flipGate) (d u) :=
      d.apply_symm_apply _
    exact congrFun (congrFun (congrArg Prod.snd eq) x) y
  have h := half (fun v : Fin 64 × Bool × Bool => gate v.1 v.2.1 v.2.2)
    (Equiv.prodCongr e (Equiv.refl _)) (fun v => hf _ _ _)
  rw [show Fintype.card (Fin 64 × Bool × Bool) = 256 by
    rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]] at h
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h

#print axioms Andreev.Six.eight
#print axioms Andreev.Six.accepted

end Andreev.Six
