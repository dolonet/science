import LiteralRead

namespace Andreev.Modular

open Andreev.Network
open scoped Classical

def hide {m n : ℕ} (_h : m ≤ n) : Literal n → Literal m
  | .inl b => .inl b
  | .inr (i,b) => if hi : i.val < m then .inr (⟨i.val,hi⟩,b) else .inl true

private theorem hide_eq_inr {m n : ℕ} (h : m ≤ n) (l : Literal n) (i : Fin m) (b : Bool) :
    hide h l = .inr (i,b) ↔ l = .inr (Fin.castLE h i,b) := by
  rcases l with a | ⟨j,a⟩
  · simp [hide]
  · by_cases hj : j.val < m
    · simp [hide, hj, Fin.ext_iff]
    · have hji : j ≠ Fin.castLE h i := fun e => hj (e ▸ i.isLt)
      simp [hide, hj, hji]

theorem hide_count {K : Type} [Field K] [Fintype K] {n m k : ℕ} {A : (Fin n → Bool) → Prop}
    (t : ReadableTable K k A) (h : m ≤ n) (i : Fin m) (b : Bool) :
    Fintype.card {u : K × K // hide h (literal t u) = .inr (i,b)} =
      (t.symbols (Fin.castLE h i) b).card := by
  classical
  let j := Fin.castLE h i
  have spec (u : K × K) :
      hide h (literal t u) = .inr (i,b) ↔ t.address j = u.1 ∧ u.2 ∈ t.symbols j b :=
    (hide_eq_inr h (literal t u) i b).trans (literal_iff t u j b)
  let e : {u : K × K // hide h (literal t u) = .inr (i,b)} ≃ ↥(t.symbols j b) :=
    { toFun := fun u => ⟨u.val.2, ((spec u.val).mp u.property).2⟩
      invFun := fun y => ⟨(t.address j,y.val), (spec _).mpr ⟨rfl,y.property⟩⟩
      left_inv := fun u => Subtype.ext (Prod.ext ((spec u.val).mp u.property).1 rfl)
      right_inv := fun _ => rfl }
  exact (Fintype.card_congr e).trans (Fintype.card_coe _)

theorem hide_look {n m : ℕ} (h : m ≤ n) (z : Fin m → Bool) (l : Literal n) :
    look z (hide h l) = allow (fun i a => if hi : i.val < m then decide (z ⟨i.val,hi⟩ = a) else true) l := by
  rcases l with a | ⟨i,a⟩
  · rfl
  · by_cases hi : i.val < m <;> simp [hide, look, allow, hi]

#print axioms Andreev.Modular.hide_count
#print axioms Andreev.Modular.hide_look

end Andreev.Modular
