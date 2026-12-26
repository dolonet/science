import Grid.ComplexityGridMin
import Mathlib.Tactic.Ring

/-!
# Section 7.2. Polynomially bounded projections and reduction closure

Each layout has two size parameters. A payload has an injective bit encoding
on a finite address set. For fixed dimensions a projection fills every
output position with a constant or one specified input bit. The size
includes both parameters in unary and a delimiter. A general reduction
must separately satisfy any chosen implementation criterion. Composition
with the concrete projections below preserves a criterion whenever it is
closed under the individual projection in use.
-/

namespace Grid.Complexity.Projection
open Finset
abbrev Shape := ℕ × ℕ
abbrev Wire (α : Type) := Bool ⊕ α

def read {α : Type} (x : α → Bool) : Wire α → Bool
  | .inl b => b
  | .inr i => x i

def plug {α β : Type} (g : β → Wire α) : Wire β → Wire α
  | .inl b => .inl b
  | .inr j => g j

theorem read_plug {α β : Type} (x : α → Bool) (g : β → Wire α) (w : Wire β) :
    read x (plug g w) = read (fun i => read x (g i)) w := by cases w <;> rfl

structure Problem where
  Data : Shape → Type
  Port : Shape → Type
  finite : ∀ s, Fintype (Port s)
  bits : ∀ s, Data s → Port s → Bool
  faithful : ∀ s, Function.Injective (bits s)
  yes : ∀ s, Data s → Prop

instance (P : Problem) (s : Shape) : Fintype (P.Port s) := P.finite s

def span (P : Problem) (s : Shape) :=
  s.1 + s.2 + 1 + Fintype.card (P.Port s)

def Growth (a b : Shape → ℕ) := ∃ c k : ℕ, ∀ s, b s ≤ c * a s ^ k

theorem growth_comp {a b d : Shape → ℕ} (u : Shape → Shape)
    (h : Growth a (b ∘ u)) (k : Growth b d) : Growth a (d ∘ u) := by
  obtain ⟨c,r,h⟩ := h
  obtain ⟨e,t,k⟩ := k
  refine ⟨e*c^t,r*t,fun s => ?_⟩
  apply (k (u s)).trans
  rw [Nat.mul_assoc,pow_mul,← mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (h s) _)

structure Reduction (P Q : Problem) where
  shape : Shape → Shape
  map : ∀ s, P.Data s → Q.Data (shape s)
  correct : ∀ s x, Q.yes (shape s) (map s x) ↔ P.yes s x
  bounded : Growth (span P) (span Q ∘ shape)

variable {P Q S : Problem}

def Reduction.thenMap (f : Reduction P Q) (g : Reduction Q S) : Reduction P S where
  shape := g.shape ∘ f.shape
  map s x := g.map _ (f.map s x)
  correct s x := (g.correct _ _).trans (f.correct s x)
  bounded := growth_comp f.shape f.bounded g.bounded

structure Copy (P Q : Problem) where
  reduction : Reduction P Q
  route : ∀ s, Q.Port (reduction.shape s) → Wire (P.Port s)
  realizes : ∀ s x j, Q.bits _ (reduction.map s x) j = read (P.bits s x) (route s j)

def Copy.thenCopy (f : Copy P Q) (g : Copy Q S) : Copy P S where
  reduction := f.reduction.thenMap g.reduction
  route s j := plug (f.route s) (g.route _ j)
  realizes s x j := by
    have e : Q.bits _ (f.reduction.map s x) = fun i => read (P.bits s x) (f.route s i) :=
      funext (f.realizes s x)
    simp only [Reduction.thenMap,Function.comp_apply,g.realizes,e,read_plug]

def fetches {α : Type} : Wire α → ℕ
  | .inl _ => 0
  | .inr _ => 1

/-- Count a fetch only for an input port. All output ports are written. -/
theorem copy_traffic (g : Copy P Q) (s : Shape) :
    (∑ j, fetches (g.route s j)) + Fintype.card (Q.Port (g.reduction.shape s)) ≤
      2 * span Q (g.reduction.shape s) := by
  have h : (∑ j, fetches (g.route s j)) ≤ ∑ _j : Q.Port (g.reduction.shape s), 1 := by
    apply sum_le_sum
    intro j _
    cases g.route s j <;> simp [fetches]
  rw [sum_const,card_univ,smul_eq_mul,mul_one] at h
  unfold span
  omega

/-- The extra requirement may constrain the computational model or uniformity.
There is no assertion that a size bound alone implies a time bound. -/
abbrev Criterion := ∀ {P Q : Problem}, Reduction P Q → Prop

def StableAt (R : Criterion) (g : Copy Q S) :=
  ∀ {P : Problem} (f : Reduction P Q), R f → R (f.thenMap g.reduction)

def HardFor (R : Criterion) (K : Problem → Prop) (Q : Problem) :=
  ∀ P, K P → ∃ f : Reduction P Q, R f

theorem transfer {R : Criterion} {K : Problem → Prop}
    (g : Copy Q S) (hr : StableAt R g) (hq : HardFor R K Q) : HardFor R K S := by
  intro P hp
  obtain ⟨f,hf⟩ := hq P hp
  exact ⟨_,hr f hf⟩

/-- When all preceding reductions are projections, the composed projection is
explicit, with no stability hypothesis. -/
theorem compose_copies (K : Problem → Prop)
    (h : ∀ P, K P → Nonempty (Copy P Q)) (g : Copy Q S) :
    ∀ P, K P → Nonempty (Copy P S) := by
  intro P hp
  obtain ⟨f⟩ := h P hp
  exact ⟨f.thenCopy g⟩

end Grid.Complexity.Projection

