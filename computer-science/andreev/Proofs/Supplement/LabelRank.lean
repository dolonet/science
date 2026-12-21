import Fractions
import Colorings

namespace Andreev.Trace

open Andreev.Comparison (tail head)
open FiniteDimensional (finrank)

variable (F Y : Type) [Field F] [AddCommGroup Y] [Module F Y]
variable {T I J : Type}

private def edgeDifference (l : T → I) (r : T → J) :
    (I ⊕ J → Y) →ₗ[F] (T → Y) where
  toFun f t := f (head I r t) - f (tail l J t)
  map_add' f g := by
    funext t
    change (f (head I r t) + g (head I r t)) - (f (tail l J t) + g (tail l J t)) =
      (f (head I r t) - f (tail l J t)) + (g (head I r t) - g (tail l J t))
    rw [add_sub_add_comm]
  map_smul' c f := by
    funext t
    change c • f (head I r t) - c • f (tail l J t) =
      c • (f (head I r t) - f (tail l J t))
    rw [smul_sub]

private theorem range_edgeDifference (l : T → I) (r : T → J) :
    LinearMap.range (edgeDifference F Y l r) = labels F Y l r := by
  ext δ
  constructor
  · rintro ⟨f, rfl⟩
    refine Submodule.mem_sup.mpr ⟨_, ⟨fun i => -f (Sum.inl i), rfl⟩,
      _, ⟨fun j => f (Sum.inr j), rfl⟩, ?_⟩
    funext t
    change -f (Sum.inl (l t)) + f (Sum.inr (r t)) =
      f (Sum.inr (r t)) - f (Sum.inl (l t))
    rw [add_comm, sub_eq_add_neg]
  · intro hδ
    obtain ⟨_, ⟨u, rfl⟩, _, ⟨v, rfl⟩, hsum⟩ := Submodule.mem_sup.mp hδ
    refine ⟨Sum.elim (fun i => -u i) v, ?_⟩
    rw [← hsum]
    funext t
    change v (r t) - (-u (l t)) = u (l t) + v (r t)
    rw [sub_neg_eq_add, add_comm]

private theorem eq_at_base (l : T → I) (r : T → J) (e : T)
    (connected : ∀ v, Relation.ReflTransGen (DG285.Sign.Adjacent (tail l J) (head I r))
      (tail l J e) v) (f : LinearMap.ker (edgeDifference F Y l r)) (v : I ⊕ J) :
    f.val (tail l J e) = f.val v := by
  have hedge (t : T) : f.val (head I r t) = f.val (tail l J t) :=
    sub_eq_zero.mp (congrFun (LinearMap.mem_ker.mp f.property) t)
  induction connected v with
  | refl => rfl
  | tail _ step ih =>
    refine ih.trans ?_
    obtain ⟨t, ⟨ht, hh⟩ | ⟨ht, hh⟩⟩ := step
    · rw [← ht, ← hh]
      exact (hedge t).symm
    · rw [← hh, ← ht]
      exact hedge t

private def constantKernelEquiv (l : T → I) (r : T → J) (e : T)
    (connected : ∀ v, Relation.ReflTransGen (DG285.Sign.Adjacent (tail l J) (head I r))
      (tail l J e) v) : Y ≃ₗ[F] LinearMap.ker (edgeDifference F Y l r) where
  toFun y := ⟨fun _ => y, LinearMap.mem_ker.mpr (funext fun _ => sub_self y)⟩
  invFun f := f.val (tail l J e)
  left_inv _ := rfl
  right_inv f := Subtype.ext (funext (eq_at_base F Y l r e connected f))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- On a connected graph, signed edge differences determine vertex labels up to a constant. -/
theorem label_rank [FiniteDimensional F Y] [Fintype I] [Fintype J]
    (l : T → I) (r : T → J) (e : T)
    (connected : ∀ v, Relation.ReflTransGen (DG285.Sign.Adjacent (tail l J) (head I r))
      (tail l J e) v) :
    finrank F (labels F Y l r) + finrank F Y =
      (Fintype.card I + Fintype.card J) * finrank F Y := by
  have rankNullity := (edgeDifference F Y l r).finrank_range_add_finrank_ker
  rw [range_edgeDifference, ← (constantKernelEquiv F Y l r e connected).finrank_eq,
    FiniteDimensional.finrank_pi_fintype] at rankNullity
  simpa [Fintype.card_sum] using rankNullity

/-- For scalar labels, the dimension is the number of vertices minus one. -/
theorem scalar_label_rank [Fintype I] [Fintype J] (l : T → I) (r : T → J) (e : T)
    (connected : ∀ v, Relation.ReflTransGen (DG285.Sign.Adjacent (tail l J) (head I r))
      (tail l J e) v) :
    finrank F (labels F F l r) = Fintype.card I + Fintype.card J - 1 := by
  have hr := label_rank F F l r e connected
  rw [FiniteDimensional.finrank_self, mul_one] at hr
  rw [← hr, Nat.add_sub_cancel]

end Andreev.Trace

#print axioms Andreev.Trace.label_rank
#print axioms Andreev.Trace.scalar_label_rank
