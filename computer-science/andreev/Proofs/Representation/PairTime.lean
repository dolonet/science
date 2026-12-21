import ChooseFactors
import FactorReadout

namespace Andreev.Bit

open Polynomial Andreev.CubicFiber Andreev.Digits

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {E T C : I → Type} [∀ i, Field (E i)] [∀ i, Fintype (T i)]
  {χ : ∀ i, (E i)ˣ →* Multiplicative (ZMod 3)}
  {y : ∀ i, T i → E i} {e : ∀ i, T i}
  {V : ∀ i, Submodule (ZMod 3) (T i → ZMod 3)}
  {z : ∀ i, Numbering (E i)} {B : ∀ i, FactorBasis (y i) (e i) (V i) (χ i)}

theorem SizeTime.flag : SizeTime x (fun _ => Numbering.bool) := WordTime.fixed x _

theorem MapTime.paired {c : ∀ i, Numbering (C i)} {d : ∀ i, C i → Fin 3}
    (digits : MapTime x c (fun _ => Numbering.fin 3) d) (size : SizeTime x c) :
    MapTime x (fun i => (c i).prod Numbering.bool) (fun _ => Numbering.fin 3)
      (fun i => pairedDigit (d i)) := by
  refine MapTime.build _ (size.prod SizeTime.flag) (SizeTime.constFin 3) ?_
  intro J G _ w s p env arg
  have digit := (digits.pull s env).apply (SizeTime.constFin 3) (arg.fst SizeTime.flag)
  have comp := (WordTime.fixed w (marks 2)).sub
    (show WordTime w (fun j => marks (d (s j) (p j).1).val) from digit)
  refine ((arg.snd SizeTime.flag).toSymbol.cond comp digit).congr (fun _ => rfl) ?_
  intro j
  rcases h : p j with ⟨i,b⟩
  cases b <;> simp [h,pairedDigit,Numbering.fin,Numbering.rank]

private theorem conjugate_eval {K : Type} [Field K] (σ : K →+* K) (hi : Function.Involutive σ)
    (P : Polynomial K) (a : K) : (P.map σ).eval a = σ (P.eval (σ a)) := by
  have eq := eval₂_hom (p := P) σ (σ a)
  rw [← eval_map, hi a] at eq
  exact eq

theorem FactorTime.conjugate {q : I → ℕ} (h : FactorTime x z B)
    (field : FieldTime x z) (order : WordTime x (fun i => marks (q i)))
    (σ : ∀ i, E i →+* E i) (pow : ∀ i a, σ i a = a ^ q i)
    (inv : ∀ i, Function.Involutive (σ i)) :
    MatrixTime x (fun i => (Numbering.fin (B i).n).prod Numbering.bool) z z
      (fun i j a => ((B i).conjugateFactor (σ i) j).eval a) := by
  have size := SizeTime.fin h.count
  refine MatrixTime.build _ (size.prod SizeTime.flag) field.size field.size ?_
  intro J G _ w s p a env hp ha
  have index := hp.fst SizeTime.flag
  have f := field.pull s env
  have degree := env.trans (order.reindex s)
  have table := h.values.pull s env
  have base := table.apply f.size f.size index ha
  have paired := f.pow (table.apply f.size f.size index (f.pow ha degree)) degree
  refine ((hp.snd SizeTime.flag).toSymbol.cond paired base).congr (fun _ => rfl) ?_
  intro j
  rcases he : p j with ⟨i,b⟩
  cases b <;> simp only [he,FactorBasis.conjugateFactor_false,FactorBasis.conjugateFactor_true,
    conjugate_eval (σ (s j)) (inv (s j)),pow, Bool.false_eq_true, if_false, if_true]

#print axioms SizeTime.flag
#print axioms MapTime.paired
#print axioms FactorTime.conjugate

end Andreev.Bit
