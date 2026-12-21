import Pins

namespace Andreev.Trace

open Andreev.Comparison Andreev.Network

variable {V E I T L J Y : Type} [DecidableEq V] [AddCommGroup Y]
variable {H : Graph V E I} {l : T → L} {r : T → J}

private def copyDifference (l : T → L) (r : T → J) (y : L ⊕ J → Y) (t : T) : Y :=
  y (head L r t) - y (tail l J t)

private theorem copyDifference_mem (F : Type) [Field F] [Module F Y] (y : L ⊕ J → Y) :
    copyDifference l r y ∈ labels F Y l r := by
  let left (i : L) := -y (.inl i)
  let right (j : J) := y (.inr j)
  apply Submodule.mem_sup.mpr
  refine ⟨_, LinearMap.mem_range_self (pullLabels F Y l) left,
    _, LinearMap.mem_range_self (pullLabels F Y r) right, ?_⟩
  funext t
  change -y (.inl (l t)) + y (.inr (r t)) = y (.inr (r t)) - y (.inl (l t))
  rw [add_comm, sub_eq_add_neg]

private theorem copyDifference_oriented (M : CopyMap H (tail l J) (head L r))
    (f : V → Y) (e : E) :
    (if M.owner (tail l J (M.place e)) = H.src e then
      copyDifference l r (f ∘ M.owner) (M.place e)
    else -copyDifference l r (f ∘ M.owner) (M.place e)) = f (H.dst e) - f (H.src e) := by
  rcases M.ends e with ⟨hl, hr⟩ | ⟨hl, hr⟩
  · simp [copyDifference, hl, hr]
  · simp [copyDifference, hl, hr, (H.loopless e).symm, neg_sub]

private def vectorCopyMap (F : Type) [Field F] [Module F Y]
    (M : CopyMap H (tail l J) (head L r)) (test : E → Y → Prop)
    (f : {f : V → Y // VecPass H test f}) :
    {d : ↥(labels F Y l r) // ∀ t, rowTest M test t (d.val t)} := by
  refine ⟨⟨copyDifference l r (f.val ∘ M.owner), copyDifference_mem F _⟩, fun t => ?_⟩
  constructor
  · intro ht
    simp [copyDifference, M.same t ht]
  · intro e he
    subst t
    rw [copyDifference_oriented]
    exact f.property.2 e

private theorem vectorCopyMap_injective (F : Type) [Field F] [Module F Y]
    (M : CopyMap H (tail l J) (head L r)) (test : E → Y → Prop) :
    Function.Injective (vectorCopyMap F M test) := by
  intro f g h
  have hrows (t : T) :
      copyDifference l r (f.val ∘ M.owner) t = copyDifference l r (g.val ∘ M.owner) t :=
    congrArg (fun d => d.val.val t) h
  have hedges (e : E) : f.val (H.dst e) - f.val (H.src e) =
      g.val (H.dst e) - g.val (H.src e) := by
    rw [← copyDifference_oriented M f.val e, ← copyDifference_oriented M g.val e,
      hrows (M.place e)]
  apply Subtype.ext
  funext v
  induction H.connected v with
  | refl => exact f.property.1.trans g.property.1.symm
  | tail _ step ih =>
    obtain ⟨e, ⟨hs, hd⟩ | ⟨hs, hd⟩⟩ := step
    · have hdiff := hedges e
      rw [hs, hd, ih] at hdiff
      exact sub_left_inj.mp hdiff
    · have hdiff := hedges e
      rw [hs, hd, ih] at hdiff
      exact sub_right_inj.mp hdiff

private theorem vectorCopyMap_surjective (F : Type) [Field F] [Module F Y]
    (M : CopyMap H (tail l J) (head L r)) (test : E → Y → Prop) :
    Function.Surjective (vectorCopyMap F M test) := by
  intro d
  obtain ⟨_, hu, _, hv, hsum⟩ := Submodule.mem_sup.mp d.val.property
  obtain ⟨u, rfl⟩ := LinearMap.mem_range.mp hu
  obtain ⟨v, rfl⟩ := LinearMap.mem_range.mp hv
  let rep (x : V) : L ⊕ J := (M.covers x).choose
  have hrep (x : V) : M.owner (rep x) = x := (M.covers x).choose_spec
  let raw : L ⊕ J → Y := Sum.elim (fun i => -u i) v
  let y (x : L ⊕ J) : Y := raw x - raw (rep (H.src H.anchor))
  have hdiff (t : T) : copyDifference l r y t = d.val.val t := by
    rw [← hsum]
    change (v (r t) - raw (rep (H.src H.anchor))) -
      (-u (l t) - raw (rep (H.src H.anchor))) = u (l t) + v (r t)
    rw [sub_sub_sub_cancel_right, sub_neg_eq_add, add_comm]
  have hcopy (t : T) (ht : t ∉ Set.range M.place) : y (head L r t) = y (tail l J t) := by
    apply sub_eq_zero.mp
    change copyDifference l r y t = 0
    rw [hdiff t]
    exact (d.property t).1 ht
  let f (x : V) : Y := y (rep x)
  have hfactor (x : L ⊕ J) : (f ∘ M.owner) x = y x := by
    apply M.propagate (fun w => y (rep (M.owner x)) = y w) _ (rep (M.owner x)) x (hrep _) rfl
    intro t ht
    simp only [hcopy t ht]
  have hrows (t : T) : copyDifference l r (f ∘ M.owner) t = d.val.val t := by
    simp only [copyDifference, hfactor]
    exact hdiff t
  have hf : VecPass H test f := by
    refine ⟨sub_self _, fun e => ?_⟩
    rw [← copyDifference_oriented M f e, hrows (M.place e)]
    exact (d.property (M.place e)).2 e rfl
  exact ⟨⟨f, hf⟩, Subtype.ext (Subtype.ext (funext hrows))⟩

/-- Row differences encode normalized vertex values and retain each edge's nonzero test. -/
theorem exact_vector_copy (F : Type) [Field F] [Module F Y] [DecidableEq Y]
    (M : CopyMap H (tail l J) (head L r)) (test : E → Y → Prop) :
    ∃ e : {f : V → Y // VecPass H test f} ≃
        {d : ↥(labels F Y l r) // ∀ t, rowTest M test t (d.val t)},
      (∀ f t, (e f).val.val t = f.val (M.owner (head L r t)) - f.val (M.owner (tail l J t))) ∧
      (∀ f i, decide ((e f).val.val (M.place i) ≠ 0) =
        decide (f.val (H.dst i) ≠ f.val (H.src i))) := by
  let e := Equiv.ofBijective (vectorCopyMap F M test)
    ⟨vectorCopyMap_injective F M test, vectorCopyMap_surjective F M test⟩
  refine ⟨e, fun _ _ => rfl, fun f i => ?_⟩
  change decide (copyDifference l r (f.val ∘ M.owner) (M.place i) ≠ 0) = _
  rcases M.ends i with ⟨hl, hr⟩ | ⟨hl, hr⟩
  · simp [copyDifference, hl, hr, sub_eq_zero]
  · simp [copyDifference, hl, hr, sub_eq_zero, ne_comm]

/-- The row encoding preserves the inequality test at every placed edge. -/
theorem vector_copy (F : Type) [Field F] [Module F Y] [DecidableEq Y]
    (M : CopyMap H (tail l J) (head L r)) (test : E → Y → Prop) :
    ∃ e : {f : V → Y // VecPass H test f} ≃
        {d : ↥(labels F Y l r) // ∀ t, rowTest M test t (d.val t)},
      ∀ f edge, decide ((e f).val.val (M.place edge) ≠ 0) =
        decide (f.val (H.dst edge) ≠ f.val (H.src edge)) := by
  obtain ⟨e, _, hhit⟩ := exact_vector_copy F M test
  exact ⟨e, hhit⟩

#print axioms vector_copy
#print axioms exact_vector_copy

end Andreev.Trace
