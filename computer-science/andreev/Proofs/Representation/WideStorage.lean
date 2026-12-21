import BuildStorage
import MonicTime
import WideDigits
import PrimeEmbed
import ReadStorage

namespace Andreev.Bit

open Polynomial Andreev.Trace

structure WideStored {u : ℕ} {K T F : Type} [Field K] [Field F] [Algebra F K] [Fintype T]
    {y : T → K} {ℓ : K →ₗ[F] (Fin u → F)} {U : Submodule F (T → Fin u → F)}
    (b : WideData y ℓ U) where
  B : Fin b.n → K[X]
  M : K[X]
  C : K[X]
  valid : Storage b.Q B M C (Fintype.card T)
  agree : ∀ t, C.eval (y t) = M.eval (y t)
  regular : ∀ a, M.eval a ≠ 0
  ratio : ∀ j a, (B j).eval a / M.eval a = (b.W j).eval a / (b.Q j).eval a

variable {I : Type*} {A : Type} {K T F : I → Type}
  [∀ i, Field (K i)] [∀ i, Field (F i)] [∀ i, Algebra (F i) (K i)]
  [∀ i, Fintype (T i)] {y : ∀ i, T i → K i}
  {u : I → ℕ} {ℓ : ∀ i, K i →ₗ[F i] (Fin (u i) → F i)}
  {U : ∀ i, Submodule (F i) (T i → Fin (u i) → F i)}
  {b : ∀ i, WideData (y i) (ℓ i) (U i)}

structure WideStoredTime (x : I → List A) (z : ∀ i, Numbering (K i))
    (d : ∀ i, WideStored (b i)) : Prop where
  product : MapTime x z z (fun i a => (d i).M.eval a)
  curve : MapTime x z z (fun i a => (d i).C.eval a)
  basis : MatrixTime x (fun i => Numbering.fin (b i).n) z z
    (fun i j a => ((d i).B j).eval a)

variable [Fintype A] {x : I → List A} {z : ∀ i, Numbering (K i)}
  {t : ∀ i, Numbering (T i)} {d : ∀ i, WideStored (b i)}

theorem WideStoredTime.pull {J : Type*} {G : Type} {w : J → List G}
    (h : WideStoredTime x z d) (s : J → I) (env : WordTime w (fun j => x (s j))) :
    WideStoredTime w (fun j => z (s j)) (fun j => d (s j)) :=
  ⟨h.product.pull s env,h.curve.pull s env,h.basis.pull s env⟩

private theorem WideFractionTime.sumValues (h : WideFractionTime x z b) (field : FieldTime x z) :
    MapTime x z z (fun i a => ∑ j, ((b i).W j).eval a / ((b i).Q j).eval a) := by
  refine MapTime.build _ field.size field.size ?_
  intro J G _ w s a env ha
  have fld := field.pull s env
  have tab := h.pull s env
  refine fld.sumFin tab.count _ ?_
  intro L H _ v r j old hj
  have localOps := fld.pull r old
  have num := (tab.num.pull r old).apply localOps.size localOps.size hj (ha.pull r old)
  have den := (tab.den.pull r old).apply localOps.size localOps.size hj (ha.pull r old)
  exact localOps.div num den

theorem WideFractionTime.storage [∀ i, Nonempty (T i)]
    (h : WideFractionTime x z b) (field : FieldTime x z)
    (rows : SizeTime x t) (addr : MapTime x t z y) (inj : ∀ i, Function.Injective (y i)) :
    ∃ d : ∀ i, WideStored (b i), WideStoredTime x z d := by
  letI : ∀ i, Nonempty (Fin (b i).n) := fun i => ⟨⟨0,(b i).pos⟩⟩
  choose B M C valid agree regular ratio prod curve using fun i =>
    exact_build_storage (y i) (inj i) (b i).Q (b i).W (b i).monic (b i).irred
      (b i).degree (b i).distinct (b i).low (b i).regular
  let out (i : I) : WideStored (b i) :=
    ⟨B i, M i, C i, valid i, agree i, regular i, ratio i⟩
  have product : MapTime x z z (fun i a => (M i).eval a) := by
    simp_rw [prod]
    refine MapTime.build _ field.size field.size ?_
    intro J G _ w s a env ha
    have fld := field.pull s env
    have tab := h.pull s env
    refine fld.prodFin tab.count _ ?_
    intro L H _ v r j old hj
    have localOps := fld.pull r old
    exact (tab.den.pull r old).apply localOps.size localOps.size hj (ha.pull r old)
  have sums := h.sumValues field
  have atRows : MapTime x t z (fun i u =>
      1 - ∑ j, ((b i).W j).eval (y i u) / ((b i).Q j).eval (y i u)) := by
    refine MapTime.build _ rows field.size ?_
    intro J G _ w s u env hu
    have fld := field.pull s env
    exact fld.sub fld.one ((sums.pull s env).apply fld.size ((addr.pull s env).apply fld.size hu))
  have poly := field.monicValues rows addr atRows
  refine ⟨out,product,?_,MatrixTime.build _ h.count field.size field.size ?_⟩
  · change MapTime x z z (fun i a => (C i).eval a)
    simp_rw [curve]
    refine MapTime.build _ field.size field.size ?_
    intro J G _ w s a env ha
    have fld := field.pull s env
    exact fld.mul ((product.pull s env).apply fld.size ha)
      (fld.add ((poly.pull s env).apply fld.size ha) ((sums.pull s env).apply fld.size ha))
  · intro J G _ w s j a env hj ha
    have fld := field.pull s env
    have num := (h.num.pull s env).apply fld.size fld.size hj ha
    have den := (h.den.pull s env).apply fld.size fld.size hj ha
    have mv := (product.pull s env).apply fld.size ha
    refine (fld.mul (fld.div num den) mv).congr (fun _ => rfl) ?_
    intro u
    dsimp only [out]
    rw [(div_eq_iff (regular (s u) (a u))).mp (ratio (s u) (j u) (a u))]

#print axioms WideStored
#print axioms WideStoredTime
#print axioms WideStoredTime.pull
#print axioms WideFractionTime.storage

end Andreev.Bit
