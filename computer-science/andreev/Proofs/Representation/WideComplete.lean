import WideBuildTime
import WideForms

namespace Andreev.Bit

open Polynomial Andreev.Trace Andreev.CubicFiber

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {K T Y Z : I → Type} [∀ i, Field (K i)] [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]
  {h p k u c : I → ℕ} [∀ i, Fact (p i).Prime] [∀ i, Algebra (ZMod (p i)) (K i)]
  [∀ i, CharP (K i) (p i)] [∀ i, Fintype (T i)] [∀ i, Nonempty (T i)]
  [∀ i, Fintype (Y i)] [∀ i, Fintype (Z i)]
  {y : ∀ i, T i → K i}
  {z : ∀ i, Numbering (K i)} {f : ∀ i, Numbering (ZMod (p i))}
  {t : ∀ i, Numbering (T i)}

/-- Construct the entire linear table, including the read map at every address. -/
theorem FieldTime.wideTable (field : FieldTime x z) (prime : FieldTime x f)
    (base : WordTime x (fun i => marks (p i))) (dim : WordTime x (fun i => marks (h i)))
    (emb : MapTime x f z (fun i => algebraMap (ZMod (p i)) (K i)))
    (e : ∀ i, K i ≃ₗ[ZMod (p i)] (Fin (h i) → ZMod (p i)))
    (coord : MatrixTime x z (fun i => Numbering.fin (h i)) f (fun i a j => e i a j))
    (cap : WordTime x (fun i => marks (k i)))
    (rows : SizeTime x t) (addr : MapTime x t z y) (inj : ∀ i, Function.Injective (y i))
    (l : ∀ i, OrbitRows (I := Y i) (y i)) (r : ∀ i, OrbitRows (I := Z i) (y i))
    (left : ValueTime x z (fun i => (l i).a)) (right : ValueTime x z (fun i => (r i).a))
    (hq : ∀ i, Fintype.card (K i) = p i ^ h i) (width : WordTime x (fun i => marks (u i)))
    (pos : ∀ i, 0 < u i) (lt : ∀ i, u i < h i)
    (degree : ∀ i, c i = 3 * FiniteDimensional.finrank (ZMod (p i))
      (labels (ZMod (p i)) (Fin (u i) → ZMod (p i)) (l i).i (r i).i) + Fintype.card (T i))
    (hc : ∀ i, c i ≤ p i ^ ((h i - 1)/2))
    (hk : ∀ i, (p i - 1) * c i ≤ k i + 1)
    (room : ∀ i, h i * ((p i - 1) * c i) +
      Fintype.card (T i) + k i ≤ Fintype.card (K i)) :
    ∃ a : ∀ i, WideTable (y i) (labels (ZMod (p i)) (Fin (u i) → ZMod (p i))
      (l i).i (r i).i) (k i), WideTableTime x z t f a := by
  obtain ⟨η,ℓ,onto,he,before,after⟩ := field.wideForms prime base dim e coord width lt hq
  have large (i : I) : 2 * (3 * FiniteDimensional.finrank (ZMod (p i))
      (labels (ZMod (p i)) (Fin (u i) → ZMod (p i)) (l i).i (r i).i) +
      Fintype.card (T i)) ≤ Fintype.card (K i) := by
    rw [← degree, hq]
    exact twice_degree (Fact.out : (p i).Prime).one_lt (Nat.zero_lt_of_lt (lt i)) (hc i)
  obtain ⟨b,frac⟩ := field.wideFractions (ℓ := ℓ) prime rows addr (SizeTime.fin width) after
    onto l r left right pos large
  obtain ⟨d,time⟩ := frac.storage field rows addr inj
  let D i := (p i - 1) * c i - 1
  have ceq (i : I) : c i = 3 * (b i).n + Fintype.card (T i) := by
    rw [(b i).rank, degree]
  have same (i : I) : (d i).C.natDegree = c i := by
    rw [(d i).valid.cdeg, Fintype.card_fin, ceq]
  have eq (i : I) : D i + 1 = (p i - 1) * c i := by
    apply Nat.sub_add_cancel
    exact Nat.mul_pos (Nat.sub_pos_of_lt (Fact.out : (p i).Prime).one_lt)
      (by rw [ceq]; exact Nat.add_pos_right _ Fintype.card_pos)
  have size : WordTime x (fun i => marks (c i)) := by
    simp_rw [ceq]
    exact ((WordTime.fixed x (marks 3)).mul frac.count).add rows.order
  have deg : WordTime x (fun i => marks (D i)) :=
    ((base.sub (WordTime.fixed x (marks 1))).mul size).sub (WordTime.fixed x (marks 1))
  obtain ⟨S,sel,card,test⟩ := field.selectTests (C := fun i => (d i).C) (M := fun i => (d i).M)
    prime base dim deg e coord hq time.curve time.product
  obtain ⟨V,Z,keep,zeros,retained,sub,disjoint,degree⟩ :=
    TestTime.retainLinear (U := S) sel field.size rows addr cap deg
      (fun i => (Nat.add_le_add_right (Nat.add_le_add_right
        ((card i).trans (Nat.mul_le_mul_left _ (eq i).le)) _) _).trans (room i))
      (fun i => Nat.le_of_succ_le_succ ((eq i).le.trans (hk i)))
  refine time.table (η := η) (V := V) (Z := Z) frac field prime base dim emb rows addr
    (SizeTime.fin width) before after he hq (fun i => Nat.succ_le_of_lt (lt_of_le_of_lt (pos i) (lt i)))
    (fun i => (same i).le.trans (hc i)) (fun i => by rw [same, eq])
    keep zeros retained disjoint degree ?_
  intro i P hP
  constructor
  · intro pass a _ ha
    simpa only [eval_mul] using pass a ha
  · exact fun check => (test i P hP).mpr (fun a ha => check a (sub i ha))

#print axioms FieldTime.wideTable

end Andreev.Bit
