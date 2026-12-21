import PairTime
import ChartTime
import ProductTime

namespace Andreev.Bit

open Polynomial Andreev.CubicFiber Andreev.Digits

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {E T K : I → Type} [∀ i, Field (E i)] [∀ i, Fintype (T i)] [∀ i, Field (K i)]
  {χ : ∀ i, (E i)ˣ →* Multiplicative (ZMod 3)}
  {y : ∀ i, T i → E i} {e : ∀ i, T i}
  {V : ∀ i, Submodule (ZMod 3) (T i → ZMod 3)}
  {z : ∀ i, Numbering (E i)} {B : ∀ i, FactorBasis (y i) (e i) (V i) (χ i)}
  {g : ∀ i, (E i)ˣ} {d : ∀ i, Fin (B i).n → Fin 3}

theorem FactorTime.splitValues (h : FactorTime x z B) (field : FieldTime x z)
    (anchor : ValueTime x z (fun i => (g i : E i)))
    (digits : MapTime x (fun i => Numbering.fin (B i).n) (fun _ => Numbering.fin 3) d) :
    MapTime x z z (fun i a => (plus (B i).H (g i) (d i) + minus (B i).H (g i) (d i)).eval a) :=
  field.traceValues (H := fun i => (B i).H) (g := g) (SizeTime.fin h.count) h.values anchor digits

theorem FactorTime.pairValues {q : I → ℕ} (h : FactorTime x z B) (field : FieldTime x z)
    (order : WordTime x (fun i => marks (q i)))
    (σ : ∀ i, E i →+* E i) (pow : ∀ i a, σ i a = a ^ q i)
    (inv : ∀ i, Function.Involutive (σ i))
    (anchor : ValueTime x z (fun i => (g i : E i)))
    (digits : MapTime x (fun i => Numbering.fin (B i).n) (fun _ => Numbering.fin 3) d) :
    MapTime x z z (fun i a =>
      (plus ((B i).conjugateFactor (σ i)) (g i) (pairedDigit (d i)) +
        minus ((B i).conjugateFactor (σ i)) (g i) (pairedDigit (d i))).eval a) :=
  field.traceValues (H := fun i => (B i).conjugateFactor (σ i)) (g := g)
    ((SizeTime.fin h.count).prod SizeTime.flag) (h.conjugate field order σ pow inv)
    anchor (digits.paired h.count)

theorem MapTime.descend {k : ∀ i, Numbering (K i)}
    {P : ∀ i, Polynomial (K i)} {U : ∀ i, Polynomial (E i)} {ι : ∀ i, K i →+* E i}
    (values : MapTime x z z (fun i a => (U i).eval a))
    (small : SizeTime x k) (large : SizeTime x z)
    (embed : MapTime x k z (fun i u => ι i u)) (eq : ∀ i, (P i).map (ι i) = U i) :
    MapTime x k k (fun i a => (P i).eval a) := by
  refine MapTime.build _ small small ?_
  intro J G _ w s a env ha
  have sm := small.pull s env
  have big := large.pull s env
  have tab := embed.pull s env
  refine tab.preimage sm big (fun j => (ι (s j)).injective) ?_
  refine ((values.pull s env).apply big (tab.apply big ha)).congr (fun _ => rfl) ?_
  intro j
  dsimp only
  rw [← eq, eval_map, eval₂_hom]

#print axioms FactorTime.splitValues
#print axioms FactorTime.pairValues
#print axioms MapTime.descend

end Andreev.Bit
