import ComparisonRows
import Sign

open Polynomial
open Andreev.CubicFiber (pull)

namespace Andreev.Comparison

variable {K T I J : Type*} [Field K]

/-- The left vertex of each comparison. -/
def tail (l : T → I) (J : Type*) (t : T) : I ⊕ J := Sum.inl (l t)

/-- The right vertex of each comparison. -/
def head (I : Type*) (r : T → J) (t : T) : I ⊕ J := Sum.inr (r t)

/-- The same table represents the accepted colorings for every choice of edge tests. -/
def ColorTable (x : T → K) (k : ℕ) (l : T → I) (r : T → J)
    (e : T) (a b : ZMod 3) : Prop :=
  ∃ (S : K → Set K) (read : T → K → Bool), ∀ A : T → Bool → Prop,
    ∃ F : {f : I ⊕ J → ZMod 3 // f (tail l J e) = a ∧ f (head I r e) = b ∧
        ∀ t, A t (decide (f (head I r t) ≠ f (tail l J t)))} ≃
      {P : K[X] // P.natDegree ≤ k ∧ ∀ z, P.eval z ∈ S z ∧
        ∀ t, x t = z → A t (read t (P.eval z))},
      ∀ f t, read t ((F f).val.eval (x t)) =
        decide (f.val (head I r t) ≠ f.val (tail l J t))

private def difference (l : T → I) (r : T → J) (f : I ⊕ J → ZMod 3)
    (t : T) : ZMod 3 :=
  f (head I r t) - f (tail l J t)

private theorem difference_outcome (l : T → I) (r : T → J)
    (f : I ⊕ J → ZMod 3) (t : T) :
    outcome (difference l r f t) = decide (f (head I r t) ≠ f (tail l J t)) := by
  simp [outcome, difference, sub_eq_zero]

private def toPinned (l : T → I) (r : T → J) (e : T) (a b : ZMod 3)
    (f : {f : I ⊕ J → ZMod 3 // f (tail l J e) = a ∧ f (head I r e) = b}) :
    Pinned (LinearMap.range (pull l) ⊔ LinearMap.range (pull r)) e (b - a) := by
  refine ⟨difference l r f.val, Submodule.mem_sup.mpr ?_, ?_⟩
  · let u (i : I) := -f.val (Sum.inl i)
    let v (j : J) := f.val (Sum.inr j)
    refine ⟨pull l u, LinearMap.mem_range.mpr ⟨u, rfl⟩,
      pull r v, LinearMap.mem_range.mpr ⟨v, rfl⟩, ?_⟩
    funext t
    change -f.val (Sum.inl (l t)) + f.val (Sum.inr (r t)) =
      f.val (Sum.inr (r t)) - f.val (Sum.inl (l t))
    rw [add_comm, sub_eq_add_neg]
  · unfold difference
    rw [f.property.1, f.property.2]

private theorem toPinned_bijective (l : T → I) (r : T → J) (e : T) (a b : ZMod 3)
    (connected : ∀ v, Relation.ReflTransGen (DG285.Sign.Adjacent (tail l J) (head I r))
      (tail l J e) v) : Function.Bijective (toPinned l r e a b) := by
  constructor
  · intro f g h
    have hdiff : difference l r f.val = difference l r g.val :=
      congrArg Subtype.val h
    have hf (t : T) : (f.val (head I r t) - a) - (f.val (tail l J t) - a) =
        difference l r f.val t := by unfold difference; ring
    have hg (t : T) : (g.val (head I r t) - a) - (g.val (tail l J t) - a) =
        difference l r f.val t := by rw [hdiff]; unfold difference; ring
    have hshift := DG285.Sign.coloring_unique (tail l J) (head I r) (tail l J e)
      connected (difference l r f.val)
      (f := fun v => f.val v - a) (g := fun v => g.val v - a)
      (sub_eq_zero.mpr f.property.1) (sub_eq_zero.mpr g.property.1) hf hg
    apply Subtype.ext
    funext v
    exact sub_left_inj.mp (congrFun hshift v)
  · intro δ
    obtain ⟨_, hu, _, hv, hsum⟩ := Submodule.mem_sup.mp δ.property.1
    obtain ⟨u, rfl⟩ := LinearMap.mem_range.mp hu
    obtain ⟨v, rfl⟩ := LinearMap.mem_range.mp hv
    let shift := a + u (l e)
    let f : I ⊕ J → ZMod 3 := Sum.elim (fun i => -u i + shift) (fun j => v j + shift)
    have hleft : f (tail l J e) = a := by
      change -u (l e) + (a + u (l e)) = a
      ring
    have hdiff (t : T) : difference l r f t = δ.val t := by
      rw [← hsum]
      change (v (r t) + shift) - (-u (l t) + shift) = u (l t) + v (r t)
      ring
    have hright : f (head I r e) = b := by
      have he := hdiff e
      unfold difference at he
      rw [hleft, δ.property.2] at he
      exact sub_left_inj.mp he
    exact ⟨⟨f, hleft, hright⟩, Subtype.ext (funext hdiff)⟩

/-- Signed edge differences give an equivalence that preserves each edge test. -/
theorem deltaEquiv (l : T → I) (r : T → J) (e : T) (a b : ZMod 3)
    (connected : ∀ v, Relation.ReflTransGen (DG285.Sign.Adjacent (tail l J) (head I r))
      (tail l J e) v)
    (A : T → Bool → Prop) :
    ∃ G : {f : I ⊕ J → ZMod 3 // f (tail l J e) = a ∧ f (head I r e) = b ∧
        ∀ t, A t (decide (f (head I r t) ≠ f (tail l J t)))} ≃
      {δ : Pinned (LinearMap.range (pull l) ⊔ LinearMap.range (pull r)) e (b - a) //
        ∀ t, A t (outcome (δ.val t))},
      (∀ f t, (G f).val.val t = f.val (head I r t) - f.val (tail l J t)) ∧
      ∀ f t, outcome ((G f).val.val t) = decide (f.val (head I r t) ≠ f.val (tail l J t)) := by
  let E := Equiv.ofBijective (toPinned l r e a b) (toPinned_bijective l r e a b connected)
  let G := E.subtypeEquiv
    (p := fun f => ∀ t, A t (decide (f.val (head I r t) ≠ f.val (tail l J t))))
    (q := fun δ => ∀ t, A t (outcome (δ.val t)))
    (fun f => by
      change (∀ t, A t (decide (f.val (head I r t) ≠ f.val (tail l J t)))) ↔
        (∀ t, A t (outcome (difference l r f.val t)))
      simp only [difference_outcome])
  let pack := Equiv.subtypeSubtypeEquivSubtypeInter
    (p := fun f : I ⊕ J → ZMod 3 => f (tail l J e) = a ∧ f (head I r e) = b)
    (q := fun f : I ⊕ J → ZMod 3 => ∀ t, A t (decide (f (head I r t) ≠ f (tail l J t))))
  let reassociate : {f : I ⊕ J → ZMod 3 // f (tail l J e) = a ∧ f (head I r e) = b ∧
        ∀ t, A t (decide (f (head I r t) ≠ f (tail l J t)))} ≃ _ :=
    (Equiv.subtypeEquivProp (funext fun _ => propext and_assoc.symm)).trans pack.symm
  exact ⟨reassociate.trans G, fun _ _ => rfl, fun f t => difference_outcome l r f.val t⟩

/-- Assigning edge differences preserves the tests and the decoded outcomes. -/
theorem tested_to_colorTable (x : T → K) (k : ℕ) (l : T → I) (r : T → J)
    (e : T) (a b : ZMod 3)
    (connected : ∀ v, Relation.ReflTransGen (DG285.Sign.Adjacent (tail l J) (head I r))
      (tail l J e) v)
    (tested : Tested x k (LinearMap.range (pull l) ⊔ LinearMap.range (pull r)) e (b - a)) :
    ColorTable x k l r e a b := by
  obtain ⟨S, read, htable⟩ := tested
  refine ⟨S, read, fun A => ?_⟩
  obtain ⟨F, hread⟩ := htable A
  obtain ⟨G, _, houtcome⟩ := deltaEquiv l r e a b connected A
  exact ⟨G.trans F, fun f t => (hread (G f) t).trans (houtcome f t)⟩

#print axioms deltaEquiv
#print axioms tested_to_colorTable

end Andreev.Comparison
