import WatchMaps
import AllValues
import CubicOrder
import GenerateGraph

namespace Andreev.Bit.PaperMenu

open Andreev.Network Andreev.Projection Polynomial

variable {V E D K : Type} [DecidableEq V] [Field K] {H : Graph V E D} {k : ℕ}

/-- The underlying graph fixes the anchor. Taking both outcomes at its copy
leaves this edge unconstrained beyond its two pins. All other tests are free. -/
abbrev Colors (H : Graph V E D) (R : E → Bool → Prop) :=
  {a // Passing H R a}

abbrev Fits (r : GraphTable (watchGraph H) K k) (R : E → Bool → Prop) :=
  {P : K[X] // P.natDegree ≤ k ∧ ∀ x, P.eval x ∈ r.menu R x}

/-- Distinct rows, selectable lists and an exact correspondence for each
mask. An arbitrary fitting polynomial must read the outcomes of its preimage. -/
structure Correct (r : GraphTable (watchGraph H) K k) : Prop where
  rows : Function.Injective (fun j : E => r.address (.inl j))
  disjoint : ∀ j, Disjoint (r.part j false) (r.part j true)
  union : ∀ (R : E → Bool → Prop) j y,
    y ∈ r.menu R (r.address (.inl j)) ↔ ∃ b, R j b ∧ y ∈ r.part j b
  fixed : ∀ (R : E → Bool → Prop) x, (∀ j, r.address (.inl j) ≠ x) →
    r.menu R x = r.marked x
  exactRead : ∀ (R : E → Bool → Prop) (P : Fits r R) j b,
    P.val.eval (r.address (.inl j)) ∈ r.part j b ↔ H.hit ((r.forTests R).symm P).val j = b
  inverse : ∀ (R : E → Bool → Prop) (P : Fits r R),
    r.forTests R ((r.forTests R).symm P) = P
  forward : ∀ (R : E → Bool → Prop) (a : Colors H R),
    (r.forTests R).symm (r.forTests R a) = a

theorem correct (r : GraphTable (watchGraph H) K k) : Correct r := by
  refine ⟨fun _ _ h => Sum.inl.inj (r.address.injective h), r.parts_disjoint, r.menu_row,
    fun R _ h => r.menu_other R h, ?_, fun R => (r.forTests R).apply_symm_apply,
    fun R => (r.forTests R).symm_apply_apply⟩
  intro R P j b
  have hr := r.watch_reads (GraphTable.allColors ((r.forTests R).symm P)) j
  change r.read (.inl j) (((r.forTests R) ((r.forTests R).symm P)).val.eval
    (r.address (.inl j))) = _ at hr
  rw [Equiv.apply_symm_apply] at hr
  exact ⟨fun h => hr.symm.trans h.2, fun h => ⟨(P.property.2 _).1,hr.trans h⟩⟩

noncomputable def bits {X : Type} (e : Numbering X) (p : X → Prop) : List Bool :=
  List.ofFn fun j => truthBit (p (e.elem j))

def array {X Y : Type} (e : Numbering X) (f : Numbering Y) (g : X → Y) : List Bool :=
  numericTable (fun j => f.rank (g (e.elem j)))

noncomputable def lists (e : Numbering E) (z : Numbering K)
    (r : GraphTable (watchGraph H) K k) :=
  wordPair (bits (z.prod z) (fun p => p.2 ∈ r.marked p.1))
    (wordPair (array e z (fun j => r.address (.inl j)))
      (wordPair (bits (e.prod z) (fun p => p.2 ∈ r.part p.1 false))
        (bits (e.prod z) (fun p => p.2 ∈ r.part p.1 true))))

noncomputable def mask (e : Numbering E) (R : E → Bool → Prop) :=
  wordPair (bits e (fun j => R j false)) (bits e (fun j => R j true))

def coeffs (z : Numbering K) (P : K[X]) (h : P.natDegree ≤ k) : List Bool :=
  bitTape z.elem (⟨P,h⟩ : BoundedPolynomial K k)

#print axioms correct

end Andreev.Bit.PaperMenu
