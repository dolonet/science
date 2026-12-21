import NearAllowed
import ReadableTable

namespace Andreev.NearTable.Layout

open Andreev.Network

variable {K : Type} [Field K] [Fintype K] [CharP K 2] {n : ℕ} (l : Layout K n)
  (p : (Fin n → Bool) → Prop)

noncomputable def matrix (z y : K) : Bool := by
  classical
  exact decide (l.Allowed p z y)

theorem matrix_iff (z y : K) : l.matrix p z y = true ↔ l.Allowed p z y := by
  classical
  simp [matrix]

abbrev Fit := {f : Poly K // ∀ z, l.matrix p z (f.val.eval z) = true}

theorem unique_fit (x : {x // p x}) :
    ∃! f : l.Fit p, f.val.val.eval = l.fill x.val (l.code x.val) := by
  obtain ⟨f,hf,uniq⟩ := (sum_rule _).mp ((l.sum_zero x.val (l.code x.val)).mpr rfl)
  have ok : ∀ z, l.matrix p z (f.val.eval z) = true := by
    intro z
    rw [l.matrix_iff,hf]
    exact l.passes x.property z
  exact ⟨⟨f,ok⟩,funext hf,fun g hg => Subtype.ext (uniq g.val (congrFun hg))⟩

theorem readable :
    ∃ t : ReadableTable K (Fintype.card K - 2) p, t.matrix = l.matrix p ∧
      t.address = l.addr ∧ ∀ i b, t.symbols i b = {l.symbol i b} := by
  classical
  choose encode spec using fun x => (l.unique_fit p x).exists
  have bij : Function.Bijective encode := by
    constructor
    · intro x y he
      apply Subtype.ext
      apply l.code_injective
      have ex := spec x
      rw [he,spec] at ex
      simpa only [l.fill_extra] using congrFun ex.symm l.extra
    · intro f
      have ok := fun z => (l.matrix_iff p _ _).mp (f.property z)
      obtain ⟨x,⟨hx,h⟩,_⟩ := l.unique_word (f := f.val) ok
      exact ⟨⟨x,hx⟩,(l.unique_fit p ⟨x,hx⟩).unique (spec _) h⟩
  let e := (Equiv.ofBijective encode bij).symm
  have reads (f : l.Fit p) (i : Fin n) :
      f.val.val.eval (l.addr i) ∈ ({l.symbol i ((e f).val i)} : Finset K) := by
    have same : encode (e f) = f := e.symm_apply_apply f
    have h := spec (e f)
    rw [same] at h
    exact Finset.mem_singleton.mpr ((congrFun h _).trans (l.fill_bit _ _ _))
  refine ⟨⟨l.matrix p,l.addr,(fun i b => {l.symbol i b}),?_,?_,e,reads⟩,
    rfl,rfl,fun _ _ => rfl⟩
  · intro i y
    rw [l.matrix_iff,l.at_bit]
    simp [symbol]
  · intro i
    exact Finset.disjoint_singleton.mpr (fun h => Bool.false_ne_true (l.symbol_injective i h))

#print axioms Andreev.NearTable.Layout.matrix_iff
#print axioms Andreev.NearTable.Layout.unique_fit
#print axioms Andreev.NearTable.Layout.readable

end Andreev.NearTable.Layout
