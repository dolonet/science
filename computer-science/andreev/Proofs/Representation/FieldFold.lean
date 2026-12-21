import FieldTime

namespace Andreev.Bit

universe u

variable {I : Type u} {A : Type} [Fintype A] {x : I → List A} {n : I → ℕ}
  {V : I → Type} {e : ∀ i, Numbering (V i)}

/-- Iterate a uniform update up to the input's unary bound, using numbered states. -/
theorem ValueTime.fold (hsize : SizeTime x e) (hn : WordTime x (fun i => marks (n i)))
    (v : ∀ i, ℕ → V i) (h0 : ValueTime x e (fun i => v i 0))
    (step : ∀ (J : Type u) {B : Type} [Fintype B] {y : J → List B}
      (s : J → I) (j : ∀ a, Fin (n (s a))),
      WordTime y (fun a => x (s a)) →
      WordTime y (fun a => marks (j a).val) →
      ValueTime y (fun a => e (s a)) (fun a => v (s a) (j a).val) →
      ValueTime y (fun a => e (s a)) (fun a => v (s a) ((j a).val + 1))) :
    ValueTime x e (fun i => v i (n i)) := by
  -- Subtract the remaining ticks from the initial clock to obtain the forward index.
  let state := fun i r => marks ((e i).rank (v i (n i - r))).val
  have initial : WordTime x (fun i => state i (n i)) :=
    h0.congr (fun _ => rfl) (fun i => by simp [state, ValueTime])
  obtain ⟨q, hq⟩ := WordTime.size hsize
  have bound (i : I) (r : ℕ) : (state i r).length ≤ q.eval (x i).length := by
    simpa [state, marks] using ((e i).rank (v i (n i - r))).isLt.le.trans
      (by simpa [marks] using hq i)
  refine (WordTime.countdown state q hn initial (fun i r _ => bound i r) ?_).congr
    (fun _ => rfl) (fun i => by simp [state])
  let J := (i : I) × Fin (n i)
  let s : J → I := fun a => a.1
  let remaining : J → ℕ := fun a => a.2.val + 1
  let j : ∀ a : J, Fin (n (s a)) := fun a =>
    ⟨n (s a) - remaining a, by
      have positive : 0 < remaining a := Nat.zero_lt_succ _
      have within : remaining a ≤ n (s a) := a.2.isLt
      omega⟩
  let payload : J → List Unit := fun a => state (s a) (remaining a)
  have env := WordTime.env remaining (fun a => x (s a)) payload
  have ticks := WordTime.ticks remaining (fun a => x (s a)) payload
  have index := WordTime.sub (env.trans (hn.reindex s)) ticks
  have acc := WordTime.acc remaining (fun a => x (s a)) payload
  refine (step J s j env index acc).congr (fun _ => rfl) ?_
  intro a
  have within : a.2.val + 1 ≤ n (s a) := a.2.isLt
  have advance : (j a).val + 1 = n (s a) - a.2.val := by
    change n (s a) - (a.2.val + 1) + 1 = n (s a) - a.2.val
    omega
  change marks ((e (s a)).rank (v (s a) ((j a).val + 1))).val =
    marks ((e (s a)).rank (v (s a) (n (s a) - a.2.val))).val
  rw [advance]

variable {K : I → Type} [∀ i, Field (K i)] {f : ∀ i, Numbering (K i)}

theorem FieldTime.powOfOne (h : FieldTime x f)
    (hone : ValueTime x f (fun _ => 1))
    (hn : WordTime x (fun i => marks (n i))) {a : ∀ i, K i}
    (ha : ValueTime x f a) : ValueTime x f (fun i => a i ^ n i) := by
  refine ValueTime.fold h.size hn (fun i r => a i ^ r)
    (hone.congr (fun _ => rfl) (fun i => by simp [ValueTime])) ?_
  intro J B _ y s j env _ acc
  exact ((h.pull s env).mul acc (ha.pull s env)).congr (fun _ => rfl)
    (fun i => by simp only [ValueTime, pow_succ])

theorem FieldTime.sumFinOfZero (h : FieldTime x f)
    (hzero : ValueTime x f (fun _ => 0))
    (hn : WordTime x (fun i => marks (n i))) (a : ∀ i, Fin (n i) → K i)
    (ha : ∀ (J : Type u) {B : Type} [Fintype B] {y : J → List B}
      (s : J → I) (j : ∀ t, Fin (n (s t))),
      WordTime y (fun t => x (s t)) →
      WordTime y (fun t => marks (j t).val) →
      ValueTime y (fun t => f (s t)) (fun t => a (s t) (j t))) :
    ValueTime x f (fun i => ∑ j : Fin (n i), a i j) := by
  let term (i : I) (r : ℕ) := if hr : r < n i then a i ⟨r, hr⟩ else 0
  let prefixSum (i : I) (r : ℕ) := (Finset.range r).sum (term i)
  have h0 : ValueTime x f (fun i => prefixSum i 0) :=
    hzero.congr (fun _ => rfl) (fun i => by simp [prefixSum, ValueTime])
  refine (ValueTime.fold h.size hn prefixSum h0 ?_).congr (fun _ => rfl) ?_
  · intro J B _ y s j env idx acc
    refine ((h.pull s env).add acc (ha J s j env idx)).congr (fun _ => rfl) ?_
    intro t
    change marks ((f (s t)).rank (prefixSum (s t) (j t).val + a (s t) (j t))).val =
      marks ((f (s t)).rank (prefixSum (s t) ((j t).val + 1))).val
    rw [show prefixSum (s t) ((j t).val + 1) =
      prefixSum (s t) (j t).val + term (s t) (j t).val from Finset.sum_range_succ _ _]
    cases j t with
    | mk r hr => simp [term, hr]
  · intro i
    change marks ((f i).rank (prefixSum i (n i))).val =
      marks ((f i).rank (∑ j : Fin (n i), a i j)).val
    rw [Finset.sum_fin_eq_sum_range]

#print axioms ValueTime.fold
#print axioms FieldTime.powOfOne
#print axioms FieldTime.sumFinOfZero

end Andreev.Bit
