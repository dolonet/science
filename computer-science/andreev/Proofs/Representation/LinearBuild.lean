import LinearTime

namespace Andreev.Bit

open Polynomial Andreev.Trace Andreev.CubicFiber

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {K T Y Z : I → Type} [∀ i, Field (K i)] [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]
  {h p k : I → ℕ} [∀ i, Fact (p i).Prime] [∀ i, Algebra (ZMod (p i)) (K i)]
  [∀ i, CharP (K i) (p i)] [∀ i, Fintype (T i)] [∀ i, Nonempty (T i)]
  [∀ i, Fintype (Y i)] [∀ i, Fintype (Z i)]
  {y : ∀ i, T i → K i}
  {z : ∀ i, Numbering (K i)} {f : ∀ i, Numbering (ZMod (p i))}
  {t : ∀ i, Numbering (T i)}

/-- Construct the entire linear table, including the read map at every address. -/
theorem FieldTime.linearTable (field : FieldTime x z) (prime : FieldTime x f)
    (base : WordTime x (fun i => marks (p i))) (dim : WordTime x (fun i => marks (h i)))
    (emb : MapTime x f z (fun i => algebraMap (ZMod (p i)) (K i)))
    (e : ∀ i, K i ≃ₗ[ZMod (p i)] (Fin (h i) → ZMod (p i)))
    (coord : MatrixTime x z (fun i => Numbering.fin (h i)) f (fun i a j => e i a j))
    (cap : WordTime x (fun i => marks (k i)))
    (rows : SizeTime x t) (addr : MapTime x t z y) (inj : ∀ i, Function.Injective (y i))
    (l : ∀ i, SideData (I := Y i) (y i)) (r : ∀ i, SideData (I := Z i) (y i))
    (left : ValueTime x z (fun i => (l i).a)) (right : ValueTime x z (fun i => (r i).a))
    (hq : ∀ i, Fintype.card (K i) = p i ^ h i) (hh : ∀ i, 2 < h i)
    (hc : ∀ i, 7 * Fintype.card (T i) ≤ p i ^ ((h i - 1)/2))
    (hk : ∀ i, (p i - 1) * (7 * Fintype.card (T i)) ≤ k i + 1)
    (room : ∀ i, h i * ((p i - 1) * (7 * Fintype.card (T i))) +
      Fintype.card (T i) + k i ≤ Fintype.card (K i)) :
    ∃ a : ∀ i, VectorTable (y i) (labels (ZMod (p i)) (Fin 2 → ZMod (p i))
      (l i).i (r i).i) (k i), VectorTableTime x z t f a := by
  obtain ⟨η,ℓ,onto,he,before,after⟩ := field.readForms prime base dim e coord hq hh
  have large (i : I) : 6 * Fintype.card (T i) ≤ Fintype.card (K i) := by
    have le := (hc i).trans (Nat.pow_le_pow_right (Fact.out : (p i).Prime).pos
      (show (h i - 1)/2 ≤ h i by omega))
    rw [hq]
    omega
  obtain ⟨b,frac⟩ := field.fractions (ℓ := ℓ) prime rows addr after onto l r left right large
  obtain ⟨d,time⟩ := frac.storage field rows addr inj
  let c i := (d i).C.natDegree
  let D i := (p i - 1) * c i - 1
  have ceq (i : I) : c i = 3 * (b i).n + Fintype.card (T i) := by
    simp only [c, (d i).valid.cdeg, Fintype.card_fin]
  have bound (i : I) : c i ≤ 7 * Fintype.card (T i) := by
    have := (b i).bound
    rw [ceq]
    omega
  have eq (i : I) : D i + 1 = (p i - 1) * c i := by
    apply Nat.sub_add_cancel
    exact Nat.mul_pos (Nat.sub_pos_of_lt (Fact.out : (p i).Prime).one_lt)
      (by rw [ceq]; exact Nat.add_pos_right _ Fintype.card_pos)
  have size : WordTime x (fun i => marks (c i)) := by
    simp_rw [ceq]
    exact ((WordTime.fixed x (marks 3)).mul frac.count).add rows.order
  have deg : WordTime x (fun i => marks (D i)) :=
    ((base.sub (WordTime.fixed x (marks 1))).mul size).sub (WordTime.fixed x (marks 1))
  have small (i : I) : D i + 1 ≤ (p i - 1) * (7 * Fintype.card (T i)) :=
    (eq i).le.trans (Nat.mul_le_mul_left _ (bound i))
  obtain ⟨S,sel,card,test⟩ := field.selectTests (C := fun i => (d i).C) (M := fun i => (d i).M)
    prime base dim deg e coord hq time.curve time.product
  obtain ⟨V,Z,keep,zeros,retained,sub,disjoint,degree⟩ :=
    TestTime.retainLinear (U := S) sel field.size rows addr cap deg
      (fun i => (Nat.add_le_add_right (Nat.add_le_add_right
        ((card i).trans (Nat.mul_le_mul_left _ (small i))) _) _).trans (room i))
      (fun i => Nat.le_of_succ_le_succ ((small i).trans (hk i)))
  refine time.table (η := η) (V := V) (Z := Z) frac field prime base dim emb rows addr
    before after he hq (fun i => (hh i).le) (fun i => (bound i).trans (hc i)) eq
    keep zeros retained disjoint degree ?_
  intro i P hP
  constructor
  · intro pass a _ ha
    simpa only [eval_mul] using pass a ha
  · exact fun check => (test i P hP).mpr (fun a ha => check a (sub i ha))

#print axioms FieldTime.linearTable

end Andreev.Bit
