import TimedForms

namespace Andreev.Bit

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {K : I → Type} [∀ i, Field (K i)] [∀ i, Fintype (K i)]
  {h p u : I → ℕ} [∀ i, Fact (p i).Prime] [∀ i, CharP (K i) (p i)]
  [∀ i, Algebra (ZMod (p i)) (K i)]
  {z : ∀ i, Numbering (K i)} {f : ∀ i, Numbering (ZMod (p i))}

/-- Embed a coordinate index by skipping the selected position. -/
def dropReadIndex {u h : ℕ} (hu : u < h) (j : Fin h) (k : Fin u) : Fin h :=
  ⟨if k.val < j.val then k.val else k.val + 1, by have := k.isLt; split <;> omega⟩

private theorem dropReadIndex_time {j : ∀ i, Fin (h i)} {k : ∀ i, Fin (u i)}
    (hu : ∀ i, u i < h i)
    (hj : ValueTime x (fun i => Numbering.fin (h i)) j)
    (hk : ValueTime x (fun i => Numbering.fin (u i)) k) :
    ValueTime x (fun i => Numbering.fin (h i)) (fun i => dropReadIndex (hu i) (j i) (k i)) := by
  change WordTime x (fun i => marks (j i).val) at hj
  change WordTime x (fun i => marks (k i).val) at hk
  change WordTime x (fun i => marks (dropReadIndex (hu i) (j i) (k i)).val)
  refine ((hk.lt hj).cond hk (hk.add (WordTime.fixed x (marks 1)))).congr (fun _ => rfl) ?_
  intro i
  by_cases lt : (k i).val < (j i).val <;> simp [dropReadIndex, lt]

/-- Search the coordinate unit vectors for the first one outside the range. -/
private theorem MatrixTime.firstMissingUnit
    (prime : FieldTime x f) (rows : SizeTime x z) (dim : SizeTime x (fun i => Numbering.fin (h i)))
    {M : ∀ i, K i → Fin (h i) → ZMod (p i)}
    (mat : MatrixTime x z (fun i => Numbering.fin (h i)) f M)
    (ex : ∀ i, ∃ j : Fin (h i), ∀ a : K i, M i a ≠ Pi.single j 1) :
    ∃ j : ∀ i, Fin (h i), ValueTime x (fun i => Numbering.fin (h i)) j ∧
      ∀ i (a : K i), M i a ≠ Pi.single (j i) 1 := by
  let missing (i : I) (j : Fin (h i)) := ∀ a : K i, M i a ≠ Pi.single j 1
  have test : TestTime x (fun i => Numbering.fin (h i)) missing := by
    refine TestTime.build missing dim ?_
    intro J B _ y s j env hj
    have testRows : TestTime y (fun b => z (s b)) (fun b a => M (s b) a ≠ Pi.single (j b) 1) := by
      refine TestTime.build _ (rows.pull s env) ?_
      intro T C _ w t a old ha
      have cols := (dim.pull s env).pull t old
      have testCols : TestTime w (fun c => Numbering.fin (h (s (t c))))
          (fun c k => M (s (t c)) (a c) k = (Pi.single (j (t c)) 1 : Fin _ → ZMod _) k) := by
        refine TestTime.build _ cols ?_
        intro U D _ v r k input hk
        have fld := ((prime.pull s env).pull t old).pull r input
        have entry := (((mat.pull s env).pull t old).pull r input).apply
          (cols.pull r input) fld.size (ha.pull r input) hk
        have eq := hk.eq ((hj.pull t old).pull r input)
        have unit : ValueTime v (fun d => f (s (t (r d))))
            (fun d => (Pi.single (j (t (r d))) 1 : Fin _ → ZMod _) (k d)) := by
          refine (ValueTime.cond eq fld.one fld.zero).congr (fun _ => rfl) ?_
          intro d
          by_cases same : k d = j (t (r d)) <;> simp [Pi.single_apply, same]
        exact entry.eq unit
      refine ((testCols.all cols).trans (WordTime.symbol _ (fun b => [!b]))).congr
        (fun _ => rfl) ?_
      intro c
      simp only [List.singleton_inj]
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.not_iff_not, truthBit_iff]
      exact ⟨fun no equal => no (congrFun equal), fun no points => no (funext points)⟩
    exact testRows.all (rows.pull s env)
  exact ⟨fun i => (Numbering.fin (h i)).first (missing i) (ex i), test.first dim ex,
    fun i => (Numbering.fin (h i)).first_spec (missing i) (ex i)⟩

/-- Compute the coordinate projection and its Artin–Schreier pullback. -/
theorem FieldTime.dropTime (field : FieldTime x z) (prime : FieldTime x f)
    (base : WordTime x (fun i => marks (p i))) (dim : WordTime x (fun i => marks (h i)))
    (e : ∀ i, K i ≃ₗ[ZMod (p i)] (Fin (h i) → ZMod (p i)))
    (coord : MatrixTime x z (fun i => Numbering.fin (h i)) f (fun i a j => e i a j))
    (width : WordTime x (fun i => marks (u i))) (hu : ∀ i, u i < h i)
    (ex : ∀ i, ∃ j : Fin (h i), ∀ a : K i, e i (a ^ p i - a) ≠ Pi.single j 1) :
    ∃ j : ∀ i, Fin (h i), (∀ i (a : K i), e i (a ^ p i - a) ≠ Pi.single (j i) 1) ∧
      MatrixTime x z (fun i => Numbering.fin (u i)) f
        (fun i a k => e i a (dropReadIndex (hu i) (j i) k)) ∧
      MatrixTime x z (fun i => Numbering.fin (u i)) f
        (fun i a k => e i (a ^ p i - a) (dropReadIndex (hu i) (j i) k)) := by
  have asMap : MapTime x z z (fun i a => a ^ p i - a) := by
    refine MapTime.build _ field.size field.size ?_
    intro J B _ y s a env ha
    have fld := field.pull s env
    exact fld.sub (fld.pow ha (env.trans (base.reindex s))) ha
  have cols := SizeTime.fin dim
  have pulled : MatrixTime x z (fun i => Numbering.fin (h i)) f
      (fun i a k => e i (a ^ p i - a) k) := by
    refine MatrixTime.build _ field.size cols prime.size ?_
    intro J B _ y s a k env ha hk
    exact (coord.pull s env).apply (cols.pull s env) (prime.size.pull s env)
      ((asMap.pull s env).apply (field.size.pull s env) ha) hk
  obtain ⟨j, hj, missing⟩ := pulled.firstMissingUnit prime field.size cols ex
  have project {M : ∀ i, K i → Fin (h i) → ZMod (p i)}
      (mat : MatrixTime x z (fun i => Numbering.fin (h i)) f M) :
      MatrixTime x z (fun i => Numbering.fin (u i)) f
        (fun i a k => M i a (dropReadIndex (hu i) (j i) k)) := by
    refine MatrixTime.build _ field.size (SizeTime.fin width) prime.size ?_
    intro J B _ y s a k env ha hk
    exact (mat.pull s env).apply (cols.pull s env) (prime.size.pull s env) ha
      (dropReadIndex_time (fun b => hu (s b)) (hj.pull s env) hk)
  exact ⟨j, missing, project coord, project pulled⟩

#print axioms Andreev.Bit.FieldTime.dropTime

end Andreev.Bit
