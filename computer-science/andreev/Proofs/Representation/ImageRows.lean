import TestColumns

namespace Andreev.Bit

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {K T : I → Type} [∀ i, Fintype (T i)] [∀ i, DecidableEq (K i)]
  {z : ∀ i, Numbering (K i)} {t : ∀ i, Numbering (T i)} {y : ∀ i, T i → K i}

theorem MapTime.imageSet (h : MapTime x t z y) (rows : SizeTime x t) (size : SizeTime x z) :
    TestTime x z (fun i a => a ∈ Finset.univ.image (y i)) := by
  refine TestTime.build _ size ?_
  intro J B _ w s a env ha
  have test : TestTime w (fun j => t (s j)) (fun j r => y (s j) r = a j) := by
    refine TestTime.build _ (rows.pull s env) ?_
    intro M G _ v l r en hr
    have target := (size.pull s env).pull l en
    exact (((h.pull s env).pull l en).apply target hr).eq (ha.pull l en)
  simpa only [Finset.mem_image, Finset.mem_univ, true_and] using test.any (rows.pull s env)

#print axioms MapTime.imageSet

end Andreev.Bit
