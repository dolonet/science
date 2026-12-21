import LinearCode

namespace Andreev.Bit

open Polynomial Andreev.Trace

universe u

variable {I : Type u} {A : Type} [Fintype A] {x : I → List A}
  {K T : I → Type} [∀ i, Field (K i)] [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]
  {h p k D : I → ℕ} [∀ i, Fact (p i).Prime] [∀ i, Algebra (ZMod (p i)) (K i)]
  [∀ i, CharP (K i) (p i)] [∀ i, Fintype (T i)] [∀ i, Nonempty (T i)]
  {y : ∀ i, T i → K i}
  {η ℓ : ∀ i, K i →ₗ[ZMod (p i)] (Fin 2 → ZMod (p i))}
  {U : ∀ i, Submodule (ZMod (p i)) (T i → Fin 2 → ZMod (p i))}
  {b : ∀ i, FractionData (y i) (ℓ i) (U i)} {d : ∀ i, Stored (b i)}
  {z : ∀ i, Numbering (K i)} {f : ∀ i, Numbering (ZMod (p i))}
  {t : ∀ i, Numbering (T i)} {V Z : ∀ i, Finset (K i)}

theorem StoredTime.table (time : StoredTime x z d) (frac : FractionTime x z b)
    (field : FieldTime x z) (prime : FieldTime x f)
    (base : WordTime x (fun i => marks (p i))) (dim : WordTime x (fun i => marks (h i)))
    (emb : MapTime x f z (fun i => algebraMap (ZMod (p i)) (K i)))
    (rows : SizeTime x t) (addr : MapTime x t z y)
    (before : MapTime x z (fun i => (f i).two) (fun i a => η i a))
    (after : MapTime x z (fun i => (f i).two) (fun i a => ℓ i a))
    (he : ∀ i a, η i (a ^ p i - a) = ℓ i a)
    (hq : ∀ i, Fintype.card (K i) = p i ^ h i) (hh : ∀ i, 2 ≤ h i)
    (hc : ∀ i, (d i).C.natDegree ≤ p i ^ ((h i - 1)/2))
    (hD : ∀ i, D i + 1 = (p i - 1) * (d i).C.natDegree)
    (keep : TestTime x z (fun i a => a ∈ V i))
    (zeros : TestTime x z (fun i a => a ∈ Z i))
    (retained : ∀ i a, y i a ∈ V i) (disjoint : ∀ i, Disjoint (V i) (Z i))
    (cap : ∀ i, k i = (Z i).card + D i)
    (test : ∀ i (P : Polynomial (K i)), P.natDegree ≤ D i →
      (Pass (p i) (h i) (d i).C ((d i).M * P) ↔
        ∀ a ∈ V i, P.eval a ∈ linearAllowed (p i) (h i) (d i).C (d i).M a)) :
    ∃ r : ∀ i, VectorTable (y i) (U i) (k i), VectorTableTime x z t f r := by
  choose r P marked read eq value using fun i => (d i).readout (η i) (he i) (hq i)
    (hh i) (hc i) (hD i) (V i) (Z i) (retained i) (disjoint i) (cap i) (test i)
  have roots := field.rootValues zeros
  refine ⟨r,?_,?_,?_⟩
  · simp only [marked]
    exact field.paddedRows (S := fun i => linearAllowed (p i) (h i) (d i).C (d i).M)
      keep zeros (field.linearTest (C := fun i => (d i).C) (M := fun i => (d i).M)
        base dim (fun i => (Numbering.size_card _).trans (hq i)) time.curve time.product)
  · refine MatrixTime.build _ rows field.size prime.size.two ?_
    intro J B _ w s u a env hu ha
    have ops := field.pull s env
    have pt := (addr.pull s env).apply ops.size hu
    have scale := (roots.pull s env).apply ops.size pt
    have prod := (time.product.pull s env).apply ops.size pt
    have power := ops.pow prod ((env.trans (base.reindex s)).sub (WordTime.fixed w (marks 1)))
    have data := ops.div (ops.div ha scale) power
    refine ((before.pull s env).apply (prime.size.pull s env).two data).congr
      (fun _ => rfl) ?_
    intro j
    dsimp only
    rw [read]
  · intro J G _ w s a env data
    have ops := field.pull s env
    have scalars := prime.pull s env
    have digits := (frac.pull s env).digits (ℓ := fun j => ℓ (s j)) ops scalars
      (rows.pull s env) (addr.pull s env) (after.pull s env) a data
    have unscaled := (time.pull s env).forward ops scalars (env.trans (base.reindex s))
      (emb.pull s env) (env.trans (frac.count.reindex s)) digits
      (fun j => P (s j) (a j)) (fun j => eq (s j) (a j))
    refine MapTime.build _ ops.size ops.size ?_
    intro L H _ v u arg old ha
    have fld := ops.pull u old
    have scale := ((roots.pull s env).pull u old).apply fld.size ha
    have poly := (unscaled.pull u old).apply fld.size ha
    refine (fld.mul scale poly).congr (fun _ => rfl) ?_
    intro j
    dsimp only
    rw [value, eval_mul]

#print axioms StoredTime.table

end Andreev.Bit
