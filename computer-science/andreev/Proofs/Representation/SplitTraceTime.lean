import TimedTrace

namespace Andreev.Bit

open Polynomial Andreev.Digits Andreev.CubicFiber Multiplicative
open scoped BigOperators

universe u

variable {I : Type u} {A : Type} {K T : I → Type}
  [∀ i, Field (K i)] [∀ i, Fintype (K i)] [∀ i, Fintype (T i)] [Fintype A]
  {x : I → List A} {k : ∀ i, Numbering (K i)} {t : ∀ i, Numbering (T i)}
  {y : ∀ i, T i → K i} {e : ∀ i, T i}
  {V : ∀ i, Submodule (ZMod 3) (T i → ZMod 3)}
  {b : I → ZMod 3} {U : ∀ i, Finset (K i)} {D : I → ℕ}
  {χ : ∀ i, (K i)ˣ →* Multiplicative (ZMod 3)} {g : ∀ i, (K i)ˣ}
  {B : ∀ i, FactorBasis (y i) (e i) (V i) (χ i)}

/-- In the split case both evaluation tables are computed over the base field. -/
theorem TraceTime.split (field : FieldTime x k) (rows : SizeTime x t)
    (addr : MapTime x t k y) (anchor : ValueTime x t e)
    (basis : FactorTime x k B) (char : CharTime x k χ)
    (unit : ValueTime x k (fun i => (g i : K i))) (label : ∀ i, toAdd (χ i (g i)) = b i)
    (hg : ∀ i, g i ≠ (g i)⁻¹) (h₂ : ∀ i, (2 : K i) ≠ 0)
    (hD : ∀ i, 0 < D i) (hn : ∀ i, 6 * (B i).n ≤ D i)
    (hsmall : ∀ i, (200 : ℝ) * (D i : ℝ) ≤ Real.sqrt (Fintype.card (K i)))
    (hsize : ∀ i, 2 * Fintype.card (K i) ≤ 3 * (U i).card) :
    ∃ a : ∀ i, TraceData (RingHom.id (K i)) (y i) (e i) (V i) (b i) (U i) (D i),
      TraceTime x k k t a := by
  let W (i : I) := ∏ j, (B i).H j
  let S (i : I) (d : Fin (B i).n → Fin 3) := plus (B i).H (g i) d + minus (B i).H (g i) d
  have data (i : I) :
      ExactTrace (RingHom.id (K i)) (y i) (e i) (V i) (χ i) (W i)
        (g i) (U i) (D i) (B i) splitDigitEquiv (S i) := by
    obtain ⟨P, _, _, _, hP, exactTrace⟩ :=
      exact_split_readout (B i) (g i) (hg i) (h₂ i) (U i) (D i) (hD i) (hn i)
        (hsmall i) (hsize i)
    rw [hP] at exactTrace
    exact exactTrace
  have embed : MapTime x k k (fun i a => RingHom.id (K i) a) := by
    refine MapTime.build _ field.size field.size ?_
    intro J G _ w s a _ ha
    exact ha
  have values : MapTime x k k (fun i r => (W i).eval r) :=
    field.productValues (SizeTime.fin basis.count) basis.values
  refine TraceTime.ofExact field.size field embed rows addr anchor basis char unit label
    values splitDigitEquiv S data ?_
  intro J G _ w s d env digits
  exact (basis.pull s env).splitValues (field.pull s env) (unit.pull s env) digits

#print axioms TraceTime.split

end Andreev.Bit
