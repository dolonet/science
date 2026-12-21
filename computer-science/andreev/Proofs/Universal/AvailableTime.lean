import PairState

namespace Andreev.Bit

open Andreev.Two

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {F K V : I → Type} [∀ i, Field (F i)] [∀ i, Field (K i)]
  [∀ i, Algebra (F i) (K i)] [∀ i, Fintype (F i)] [∀ i, Fintype (K i)]
  [∀ i, Fintype (V i)] [∀ i, DecidableEq (K i)]
  {f : ∀ i, Numbering (F i)} {k : ∀ i, Numbering (K i)} {e : ∀ i, Numbering (V i)}
  {q : ∀ i, SquareField (F i) (K i)} {r : ∀ i, V i → Reflection (F i)}

theorem QuadraticTime.nextPoint (h : QuadraticTime x f k q) (size : SizeTime x e)
    (hr : ReflectionList x e f r)
    (room : ∀ i, 2 * Fintype.card (V i) + 2 ≤ Fintype.card (F i))
    {j : ∀ i, Fin (e i).size} (hj : WordTime x (fun i => marks (j i).val)) {t : ∀ i, V i → K i}
    (ht : MapTime x e k t) :
    ValueTime x k (fun i => (q i).nextPoint (r i) (e i) (k i) (room i) (j i) (t i)) := by
  have site : ValueTime x e (fun i => (e i).elem (j i)) := by
    simpa only [ValueTime, Numbering.rank, Equiv.symm_apply_apply] using hj
  have pool := h.pool (hr.apply h.base.size site)
  have available : TestTime x k (fun i => (q i).available (r i) (e i) (j i) (t i)) := by
    refine TestTime.build _ h.ext.size ?_
    intro J B _ y s z env hz
    have earlier : TestTime y (fun u => e (s u)) (fun u a =>
        ((e (s u)).rank a).val < (j (s u)).val →
          z u ≠ t (s u) a ∧ z u ≠ (q (s u)).σ (t (s u) a)) := by
      refine TestTime.build _ (size.pull s env) ?_
      intro T C _ w v a sub ha
      have hw := sub.trans (env.reindex v)
      have quad := h.pull (s ∘ v) hw
      have point := hz.pull v sub
      have prev := (ht.pull (s ∘ v) hw).apply quad.ext.size ha
      have distinct := (point.eq prev).truthNot.truthAnd (point.eq (quad.conj prev)).truthNot
      have before := (WordTime.lt ha (hw.trans (hj.reindex (s ∘ v)))).ofDecide
      refine before.truthCases ?_ ?_
      · refine (distinct.reindex Subtype.val).congr (fun _ => rfl) ?_
        intro u
        congr 1
        apply Bool.eq_iff_iff.mpr
        rw [truthBit_iff, truthBit_iff]
        exact ⟨fun h _ => h, fun h => h u.property⟩
      · refine (WordTime.fixed _ [true]).congr (fun _ => rfl) ?_
        intro u
        congr 1
        apply Bool.eq_iff_iff.mpr
        rw [truthBit_iff]
        exact ⟨fun _ hlt => (u.property hlt).elim, fun _ => rfl⟩
    exact ((pool.pull s env).apply hz).truthAnd (earlier.all (size.pull s env))
  exact available.first h.ext.size (fun i => (q i).supply (r i) (e i) (room i) (j i) (t i))

end Andreev.Bit

#print axioms Andreev.Bit.QuadraticTime.nextPoint
