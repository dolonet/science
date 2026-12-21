import RoutePredicate
import SearchNumber

namespace Andreev.Bit

/-- Decide membership in the union of retained rows and numbered addresses. -/
theorem MapTime.retain {I : Type*} {A : Type} [Fintype A] {x : I → List A}
    {K T : I → Type} [∀ i, Fintype (T i)] [∀ i, DecidableEq (K i)]
    {z : ∀ i, Numbering (K i)} {t : ∀ i, Numbering (T i)}
    {u : ∀ i, T i → K i} {R : ∀ i, Finset (K i)}
    (addr : MapTime x t z u) (ts : SizeTime x t) (zs : SizeTime x z)
    (test : TestTime x z (fun i a => a ∈ R i)) :
    TestTime x z (fun i a => a ∈ (R i ∪ Finset.univ.image (u i))) := by
  refine TestTime.build _ zs ?_
  intro J B _ y s a env ha
  have count := ts.pull s env
  have hits : TestTime y (fun j => t (s j)) (fun j r => u (s j) r = a j) := by
    refine TestTime.build _ count ?_
    intro M G _ v l r en hr
    have read := ((addr.pull s env).pull l en).apply ((zs.pull s env).pull l en) hr
    exact read.eq (ha.pull l en)
  simpa only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] using
    (((test.pull s env).apply ha).truthOr (hits.any count))

#print axioms Andreev.Bit.MapTime.retain

end Andreev.Bit
