import PoolTime

namespace Andreev.Bit

open Polynomial Andreev.CubicFiber Andreev.PowerTest

variable {I : Type*} {A : Type} {E T C : I → Type}
  [∀ i, Field (E i)] [∀ i, Fintype (T i)]
  {χ : ∀ i, (E i)ˣ →* Multiplicative (ZMod 3)}
  {y : ∀ i, T i → E i} {e : ∀ i, T i}
  {V : ∀ i, Submodule (ZMod 3) (T i → ZMod 3)}

structure FactorTime (x : I → List A) (z : ∀ i, Numbering (E i))
    (B : ∀ i, FactorBasis (y i) (e i) (V i) (χ i)) : Prop where
  count : WordTime x (fun i => marks (B i).n)
  values : MatrixTime x (fun i => Numbering.fin (B i).n) z z
    (fun i j a => ((B i).H j).eval a)

variable [Fintype A] {x : I → List A} {z : ∀ i, Numbering (E i)}
  {B : ∀ i, FactorBasis (y i) (e i) (V i) (χ i)}

theorem FactorTime.pull {J : Type*} {G : Type} {w : J → List G}
    (h : FactorTime x z B) (s : J → I) (env : WordTime w (fun j => x (s j))) :
    FactorTime w (fun j => z (s j)) (fun j => B (s j)) :=
  ⟨env.trans (h.count.reindex s),h.values.pull s env⟩

theorem FactorTime.ofSelected {c : ∀ i, Numbering (C i)}
    {P : ∀ i, C i → Polynomial (E i)} {n : I → ℕ} {ix : ∀ i, Fin (n i) → C i}
    (field : FieldTime x z) (cols : SizeTime x c)
    (values : MatrixTime x c z z (fun i j u => (P i j).eval u))
    (pivot : ValueTime x z (fun i => y i (e i)))
    (count : WordTime x (fun i => marks (n i)))
    (index : MapTime x (fun i => Numbering.fin (n i)) c ix)
    (same : ∀ i, (B i).n = n i)
    (spec : ∀ i (j : Fin (B i).n) (k : Fin (n i)), j.val = k.val →
      (B i).H j = cubic_anchor_normalize (P i (ix i k)) (y i (e i))) :
    FactorTime x z B := by
  have nb : WordTime x (fun i => marks (B i).n) :=
    count.congr (fun _ => rfl) (fun i => congrArg marks (same i).symm)
  refine ⟨nb,MatrixTime.build _ nb field.size field.size ?_⟩
  intro J G _ w s j a env hj ha
  have f := field.pull s env
  let k (t : J) := Fin.cast (same (s t)) (j t)
  have hk : ValueTime w (fun t => Numbering.fin (n (s t))) k := hj
  have col := (index.pull s env).apply (cols.pull s env) hk
  have table := values.pull s env
  have base := table.apply f.size f.size col (pivot.pull s env)
  have row := table.apply f.size f.size col ha
  refine (f.mul (f.inv base) row).congr (fun _ => rfl) ?_
  intro t
  dsimp only
  rw [spec (s t) (j t) (k t) rfl, cubic_anchor_normalize, eval_mul, eval_C]

#print axioms FactorTime
#print axioms FactorTime.pull
#print axioms FactorTime.ofSelected

end Andreev.Bit
