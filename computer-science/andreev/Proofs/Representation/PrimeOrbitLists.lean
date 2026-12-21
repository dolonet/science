import PrimeTables
import Colorings

/-! A table with fixed, disjoint comparison lists before choosing any tests. -/

namespace Andreev.Comparison

open Polynomial Andreev.CubicFiber

variable {K T I J : Type*} [Field K] [Fintype K]

/-- At each address take the union of exactly the lists selected by A.
At other rows keep the original allowed set. -/
def ListTable (x : T → K) (k : ℕ) (l : T → I) (r : T → J) (e : T) (a b : ZMod 3) : Prop :=
  Function.Injective x ∧
  ∃ (S : K → Finset K) (L : T → Bool → Finset K),
    (∀ t, Disjoint (L t false) (L t true)) ∧
    (∀ t z, z ∈ S (x t) ↔ z ∈ L t false ∨ z ∈ L t true) ∧
    ∀ A : T → Bool → Prop,
      ∃ F : {f : I ⊕ J → ZMod 3 // f (tail l J e) = a ∧ f (head I r e) = b ∧
          ∀ t, A t (decide (f (head I r t) ≠ f (tail l J t)))} ≃
        {P : K[X] // P.natDegree ≤ k ∧ ∀ z, P.eval z ∈ S z ∧
          ∀ t, x t = z → ∃ d, A t d ∧ P.eval z ∈ L t d},
        ∀ f t, (F f).val.eval (x t) ∈
          L t (decide (f.val (head I r t) ≠ f.val (tail l J t)))

theorem lists_of_colorTable {x : T → K} {k : ℕ} {l : T → I} {r : T → J}
    {e : T} {a b : ZMod 3} (hx : Function.Injective x)
    (h : ColorTable x k l r e a b) : ListTable x k l r e a b := by
  classical
  obtain ⟨S, read, htable⟩ := h
  let R (z : K) := Finset.univ.filter fun u => u ∈ S z
  let L (t : T) (d : Bool) := (R (x t)).filter fun u => read t u = d
  have hr (z u : K) : u ∈ R z ↔ u ∈ S z := by simp [R]
  have hl (t : T) (d : Bool) (u : K) : u ∈ L t d ↔ u ∈ S (x t) ∧ read t u = d := by
    rw [show L t d = _ from rfl, Finset.mem_filter, hr]
  refine ⟨hx, R, L, ?_, ?_, ?_⟩
  · intro t
    exact Finset.disjoint_left.mpr fun u hf ht =>
      Bool.false_ne_true (((hl _ _ _).mp hf).2.symm.trans ((hl _ _ _).mp ht).2)
  · intro t z
    rw [hr, hl, hl]
    cases read t z <;> simp
  intro A
  obtain ⟨F, hF⟩ := htable A
  let G := (Equiv.refl K[X]).subtypeEquiv
    (p := fun P => P.natDegree ≤ k ∧ ∀ z, P.eval z ∈ S z ∧
      ∀ t, x t = z → A t (read t (P.eval z)))
    (q := fun P => P.natDegree ≤ k ∧ ∀ z, P.eval z ∈ R z ∧
      ∀ t, x t = z → ∃ d, A t d ∧ P.eval z ∈ L t d)
    (by
      intro P
      simp only [Equiv.refl_apply, hr, hl]
      apply and_congr_right
      intro _
      apply forall_congr'
      intro z
      apply and_congr_right
      intro hz
      apply forall_congr'
      intro t
      apply forall_congr'
      intro htz
      subst z
      simp [hz])
  refine ⟨F.trans G, ?_⟩
  intro f t
  exact (hl _ _ _).mpr ⟨((F f).property.2 (x t)).1, hF f t⟩

/-- A prime-field comparison table conditional only on the placed graph,
the anchor and the stated numerical bounds. -/
theorem prime_orbit_lists [Fintype T] [Fintype I] [Fintype J] {p : ℕ} [Fact p.Prime]
    {x : T → ZMod p} (hx : Function.Injective x) (e : T)
    (left : SideData (I := I) x) (right : SideData (I := J) x)
    (connected : ∀ v, Relation.ReflTransGen
      (DG285.Sign.Adjacent (tail left.i J) (head I right.i)) (tail left.i J e) v)
    (hp : 5 ≤ p) (a b : ZMod 3) (hab : a ≠ b)
    (k D : ℕ) (hk : k ≤ p / 3) (hD : 0 < D) (hd : D ≤ k)
    (hn : 6 * (Fintype.card T - 1) ≤ D)
    (hsmall : (200 : ℝ) * (D : ℝ) ≤ Real.sqrt p) :
    ListTable x k left.i right.i e a b :=
  lists_of_colorTable hx (tested_to_colorTable x k left.i right.i e a b connected
    (prime_comparison_table e left right hp (b - a) (sub_ne_zero.mpr hab.symm)
      k D hk hD hd hn hsmall))

#print axioms lists_of_colorTable
#print axioms prime_orbit_lists

end Andreev.Comparison
