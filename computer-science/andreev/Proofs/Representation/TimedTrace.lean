import TraceValues
import OrbitTables

namespace Andreev.Bit

open Polynomial Andreev.Comparison Andreev.Digits Andreev.CubicFiber Multiplicative
open scoped BigOperators

universe u

/-- A fixed correspondence, shared between forward evaluation and reading. -/
structure TraceData {K E T : Type} [Field K] [Field E] [Fintype K]
    (ι : K →+* E) (y : T → K) (e : T)
    (V : Submodule (ZMod 3) (T → ZMod 3)) (b : ZMod 3) (U : Finset K) (D : ℕ) where
  χ : Eˣ →* Multiplicative (ZMod 3)
  g : Eˣ
  W : K[X]
  F : Pinned V e b ≃ {Z : K[X] // Pass ι W (y e) g U D Z}
  reads : ∀ δ t (v : Eˣ),
    ι ((F δ).val.eval (y t)) = ι (W.eval (y t)) * ((v : E) + ↑(v⁻¹ : Eˣ)) →
    (δ.val t = 0 ↔ toAdd (χ v) = 0)

variable {I : Type u} {A : Type} {K E T : I → Type}
  [∀ i, Field (K i)] [∀ i, Field (E i)] [∀ i, Fintype (K i)]
  {ι : ∀ i, K i →+* E i} {y : ∀ i, T i → K i} {e : ∀ i, T i}
  {V : ∀ i, Submodule (ZMod 3) (T i → ZMod 3)}
  {b : I → ZMod 3} {U : ∀ i, Finset (K i)} {D : I → ℕ}

structure TraceTime (x : I → List A) (k : ∀ i, Numbering (K i))
    (z : ∀ i, Numbering (E i)) (t : ∀ i, Numbering (T i))
    (a : ∀ i, TraceData (ι i) (y i) (e i) (V i) (b i) (U i) (D i)) : Prop where
  char : CharTime x z (fun i => (a i).χ)
  unit : ValueTime x z (fun i => ((a i).g : E i))
  values : MapTime x k k (fun i r => (a i).W.eval r)
  forward : ∀ (J : Type u) {G : Type} [Fintype G] {w : J → List G}
    (s : J → I) (δ : ∀ j, Pinned (V (s j)) (e (s j)) (b (s j))),
    WordTime w (fun j => x (s j)) →
    MapTime w (fun j => t (s j)) (fun _ => colorNum) (fun j => (δ j).val) →
    MapTime w (fun j => k (s j)) (fun j => k (s j))
      (fun j r => (((a (s j)).F (δ j)).val.eval r))

variable [∀ i, Fintype (T i)] [Fintype A] {x : I → List A}
  {k : ∀ i, Numbering (K i)} {t : ∀ i, Numbering (T i)} {z : ∀ i, Numbering (E i)}
  {χ : ∀ i, (E i)ˣ →* Multiplicative (ZMod 3)} {g : ∀ i, (E i)ˣ}
  {B : ∀ i, FactorBasis (ι i ∘ y i) (e i) (V i) (χ i)}

theorem TraceTime.ofExact (small : SizeTime x k) (field : FieldTime x z)
    (embed : MapTime x k z (fun i a => ι i a)) (rows : SizeTime x t)
    (addr : MapTime x t k y) (anchor : ValueTime x t e)
    (basis : FactorTime x z B) (char : CharTime x z χ)
    (unit : ValueTime x z (fun i => (g i : E i))) (label : ∀ i, toAdd (χ i (g i)) = b i)
    {W : ∀ i, Polynomial (K i)} (values : MapTime x k k (fun i r => (W i).eval r))
    (φ : Fin 3 ≃ ZMod 3) (S : ∀ i, (Fin (B i).n → Fin 3) → Polynomial (E i))
    (data : ∀ i, ExactTrace (ι i) (y i) (e i) (V i) (χ i) (W i) (g i) (U i) (D i)
      (B i) φ (S i))
    (time : ∀ (J : Type u) {G : Type} [Fintype G] {w : J → List G}
      (s : J → I) (d : ∀ j, Fin (B (s j)).n → Fin 3), WordTime w (fun j => x (s j)) →
      MapTime w (fun j => Numbering.fin (B (s j)).n) (fun _ => Numbering.fin 3) d →
      MapTime w (fun j => z (s j)) (fun j => z (s j))
        (fun j r => (S (s j) (d j)).eval r)) :
    ∃ a : ∀ i, TraceData (ι i) (y i) (e i) (V i) (b i) (U i) (D i),
      TraceTime x k z t a := by
  have hb : (fun i => toAdd (χ i (g i))) = b := funext label
  subst b
  unfold ExactTrace at data
  choose F reads formula using data
  refine ⟨fun i => ⟨χ i, g i, W i, F i, reads i⟩, char, unit, values, ?_⟩
  intro J G _ w s δ env labels
  choose d code eq using fun j => formula (s j) (δ j)
  have cols := embed.comp addr rows small field.size
  have digit := (basis.pull s env).digits (field.pull s env) (char.pull s env)
    (rows.pull s env) (cols.pull s env) (anchor.pull s env) labels
    (fun j => (δ j).property.1) φ (d := d) (fun j r => by
      rw [(δ j).property.2]
      exact code j r)
  exact (time J s d env digit).descend (small.pull s env) (field.size.pull s env)
    (embed.pull s env) eq

#print axioms TraceTime.ofExact

end Andreev.Bit
