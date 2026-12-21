import TimedWords
import DenseImages

open scoped BigOperators

namespace Andreev.Bit

noncomputable def ShortFamily.images {F : Type} [Field F] [Fintype F] [DecidableEq F] {l : ℕ}
    (t : ShortFamily F l) (x : Option F) : Finset (Option F) :=
  Finset.univ.image (fun i => Andreev.Word.walk t.c (t.w i) x)

theorem ShortFamily.dense {F : Type} [Field F] [Fintype F] [DecidableEq F] {l : ℕ}
    (t : ShortFamily F l) :
    2 * Fintype.card (Option F) ^ 2 ≤ 7 * ∑ x, (t.images x).card := by
  refine Andreev.Word.images_dense_strong (fun i => Andreev.Word.walk t.c (t.w i))
    (by simp) Fintype.one_lt_card ?_
  intro i j h
  convert Andreev.Word.walk_agreement t.nz (fun eq => h (t.distinct eq)) using 4

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {K : I → Type} [∀ i, Field (K i)] [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]
  {e : ∀ i, Numbering (K i)} {L : I → ℕ} {t : ∀ i, ShortFamily (K i) (L i)}

theorem FieldTime.images (field : FieldTime x e)
    (hc : ValueTime x e (fun i => (t i).c)) (hw : WordsTime x e (fun i => (t i).w)) :
    TestTime x (fun i => (e i).option.prod (e i).option)
      (fun i p => p.2 ∈ (t i).images p.1) := by
  have optionSize := field.size.option
  refine TestTime.build _ (optionSize.prod optionSize) ?_
  intro J B _ y s p env arg
  have size := field.size.pull s env
  have first := arg.fst (optionSize.pull s env)
  have last := arg.snd (optionSize.pull s env)
  have test : TestTime y (fun j => e (s j))
      (fun j a => Andreev.Word.walk (t (s j)).c ((t (s j)).w a) (p j).1 = (p j).2) := by
    refine TestTime.build _ size ?_
    intro T D _ u r a old ha
    have source := old.trans (env.reindex r)
    have word := hw T (fun k => s (r k)) a source ha
    exact ((field.pull _ source).walkTime (hc.pull _ source) word
      (first.pull r old)).eq (last.pull r old)
  refine (test.any size).congr (fun _ => rfl) ?_
  intro j
  simp only [ShortFamily.images, Finset.mem_image, Finset.mem_univ, true_and]

#print axioms ShortFamily.images
#print axioms ShortFamily.dense
#print axioms FieldTime.images

end Andreev.Bit
