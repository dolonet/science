import WideData

namespace Andreev.Bit

open Polynomial Andreev.Trace Andreev.CubicFiber FiniteDimensional

variable {I : Type*} {A : Type} {K T F Y Z : I → Type}
  [∀ i, Field (K i)] [∀ i, Field (F i)] [∀ i, Algebra (F i) (K i)]
  [∀ i, Fintype (T i)] {y : ∀ i, T i → K i}
  {u : I → ℕ} {ℓ : ∀ i, K i →ₗ[F i] (Fin (u i) → F i)}
  {U : ∀ i, Submodule (F i) (T i → Fin (u i) → F i)}

structure WideFractionTime (x : I → List A) (z : ∀ i, Numbering (K i))
    (B : ∀ i, WideData (y i) (ℓ i) (U i)) : Prop where
  count : WordTime x (fun i => marks (B i).n)
  den : MatrixTime x (fun i => Numbering.fin (B i).n) z z
    (fun i j a => ((B i).Q j).eval a)
  num : MatrixTime x (fun i => Numbering.fin (B i).n) z z
    (fun i j a => ((B i).W j).eval a)

variable [Fintype A] {x : I → List A} {z : ∀ i, Numbering (K i)}
  {f : ∀ i, Numbering (F i)} {t : ∀ i, Numbering (T i)}
  {B : ∀ i, WideData (y i) (ℓ i) (U i)}

theorem WideFractionTime.pull {J : Type*} {G : Type} {w : J → List G}
    (h : WideFractionTime x z B) (s : J → I) (env : WordTime w (fun j => x (s j))) :
    WideFractionTime w (fun j => z (s j)) (fun j => B (s j)) :=
  ⟨env.trans (h.count.reindex s),h.den.pull s env,h.num.pull s env⟩

private theorem selectedValues {C : I → Type} {c : ∀ i, Numbering (C i)}
    {P : ∀ i, C i → Polynomial (K i)} {n m : I → ℕ} {ix : ∀ i, Fin (n i) → C i}
    (R : ∀ i, Fin (m i) → Polynomial (K i))
    (field : FieldTime x z) (cols : SizeTime x c)
    (values : MatrixTime x c z z (fun i j u => (P i j).eval u))
    (count : WordTime x (fun i => marks (m i)))
    (index : MapTime x (fun i => Numbering.fin (n i)) c ix)
    (same : ∀ i, m i = n i)
    (spec : ∀ i j, R i j = P i (ix i (Fin.cast (same i) j))) :
    MatrixTime x (fun i => Numbering.fin (m i)) z z (fun i j a => (R i j).eval a) := by
  refine MatrixTime.build _ count field.size field.size ?_
  intro J G _ w s j a env hj ha
  have f := field.size.pull s env
  let k (t : J) := Fin.cast (same (s t)) (j t)
  have hk : ValueTime w (fun t => Numbering.fin (n (s t))) k := hj
  have col := (index.pull s env).apply (cols.pull s env) hk
  exact ((values.pull s env).apply f f col ha).congr (fun _ => rfl)
    (fun t => by dsimp only; rw [spec (s t) (j t)])

theorem FieldTime.wideFractions [∀ i, Fintype (K i)] [∀ i, Fintype (Y i)] [∀ i, Fintype (Z i)]
    [∀ i, Nonempty (T i)]
    (field : FieldTime x z) (prime : FieldTime x f)
    (rows : SizeTime x t) (addr : MapTime x t z y)
    (width : SizeTime x (fun i => Numbering.fin (u i)))
    (read : MatrixTime x z (fun i => Numbering.fin (u i)) f (fun i a k => ℓ i a k))
    (onto : ∀ i, Function.Surjective (ℓ i))
    (l : ∀ i, OrbitRows (I := Y i) (y i)) (r : ∀ i, OrbitRows (I := Z i) (y i))
    (left : ValueTime x z (fun i => (l i).a)) (right : ValueTime x z (fun i => (r i).a))
    (hu : ∀ i, 0 < u i)
    (room : ∀ i, 2 * (3 * finrank (F i) (labels (F i) (Fin (u i) → F i)
      (l i).i (r i).i) + Fintype.card (T i)) ≤ Fintype.card (K i)) :
    ∃ B : ∀ i, WideData (y i) (ℓ i)
      (labels (F i) (Fin (u i) → F i) (l i).i (r i).i), WideFractionTime x z B := by
  let den i := fractionDen (l i).a (r i).a
  let num i := fractionNumPoly (l i).a (r i).a
  let col i := fractionColumn (l i).a (r i).a (y i) (ℓ i)
  let U i := labels (F i) (Fin (u i) → F i) (l i).i (r i).i
  letI : ∀ i, Fintype (FractionIndex (l i).a (r i).a) :=
    fun i => Fintype.ofEquiv _ (fractionNum (z i) (l i).a (r i).a).elem
  obtain ⟨cols, denominators, numerators⟩ := field.fractionValues left right
  have matrix := field.wideMatrix (ℓ := ℓ) prime rows addr width read left right
  have enough (i : I) (S : Finset (Polynomial (K i))) (h : S.card < finrank (F i) (U i)) :
      2 * (3 * S.card + 4) ≤ Fintype.card (K i) := by
    have hc := room i
    have := Fintype.card_pos (α := T i)
    dsimp only [U] at h
    omega
  have large (i : I) : 2 * (3 * (∅ : Finset (Polynomial (K i))).card + 4) ≤ Fintype.card (K i) :=
    enough i ∅ (by simpa [U] using (label_dim (F i) (hu i) (l i).i (r i).i).1)
  have same := MatrixTime.samePoly (P := den) denominators cols field.size (by
    intro i j
    have := Fintype.card_pos (α := T i)
    have h := large i
    dsimp [den]
    rw [fractionDen_degree]
    omega)
  have allCols (i : I) : Submodule.span (F i) (Set.range (col i)) = U i := by
    simpa [col,U] using orbit_fraction_span (l i) (r i) (ℓ i) (onto i) ∅ (large i)
  have keep (i : I) (S : Finset (Polynomial (K i))) (h : S.card < finrank (F i) (U i)) :
      Submodule.span (F i) (col i '' {a | den i a ∉ S}) = U i := by
    exact orbit_fraction_span (l i) (r i) (ℓ i) (onto i) S (enough i S h)
  obtain ⟨n, ix, count, index, inj, ind, span, dim⟩ :=
    MatrixTime.distinctAlong (U := U) (col := col) (den := den)
      (fun i => wideRows (u i) (F i) (T i)) matrix (rows.prod width)
      cols prime same allCols keep
  choose D matching spec using fun i => packWide (y i) (ℓ i) (hu i) (l i) (r i) (ix i)
    (inj i) (ind i) (span i) (dim i)
  have count' : WordTime x (fun i => marks (D i).n) :=
    count.congr (fun _ => rfl) (fun i => congrArg marks (matching i).symm)
  exact ⟨D,count',selectedValues (P := den) (fun i => (D i).Q)
    field cols denominators count' index matching (fun i => (spec i).1),
    selectedValues (P := num) (fun i => (D i).W)
    field cols numerators count' index matching (fun i => (spec i).2)⟩

#print axioms WideFractionTime
#print axioms WideFractionTime.pull
#print axioms FieldTime.wideFractions

end Andreev.Bit
