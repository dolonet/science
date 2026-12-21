import InverseNumber
import SumNumber

namespace Andreev.Bit

universe u

variable {I : Type u} {A : Type} [Fintype A] {x : I → List A} {n : I → ℕ}

/-- Iterate a uniform update with a computable unary bound on the state length. -/
theorem WordTime.foldBounded {C : Type} [Fintype C] {b : I → ℕ}
    (hbound : WordTime x (fun i => marks (b i)))
    (hn : WordTime x (fun i => marks (n i)))
    (v : I → ℕ → List C) (h0 : WordTime x (fun i => v i 0))
    (hsize : ∀ i r, r ≤ n i → (v i r).length ≤ b i)
    (step : ∀ (J : Type u) {B : Type} [Fintype B] {y : J → List B}
      (s : J → I) (j : ∀ a, Fin (n (s a))),
      WordTime y (fun a => x (s a)) →
      WordTime y (fun a => marks (j a).val) →
      WordTime y (fun a => v (s a) (j a).val) →
      WordTime y (fun a => v (s a) ((j a).val + 1))) :
    WordTime x (fun i => v i (n i)) := by
  -- The forward index is the number of ticks already consumed.
  let state (i : I) (r : ℕ) := v i (n i - r)
  have initial : WordTime x (fun i => state i (n i)) :=
    h0.congr (fun _ => rfl) (fun i => by simp [state])
  obtain ⟨q, hq⟩ := hbound.size
  have bound (i : I) (r : ℕ) : (state i r).length ≤ q.eval (x i).length :=
    (hsize i (n i - r) (Nat.sub_le _ _)).trans (by simpa [marks] using hq i)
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
  let payload : J → List C := fun a => state (s a) (remaining a)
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
  change v (s a) ((j a).val + 1) = v (s a) (n (s a) - a.2.val)
  rw [advance]

variable {V W : I → Type} {e : ∀ i, Numbering (V i)} {f : ∀ i, Numbering (W i)}

/-- Iterate a uniform update of a table with fixed numbered domain and codomain. -/
theorem MapTime.fold (domain : SizeTime x e) (codomain : SizeTime x f)
    (hn : WordTime x (fun i => marks (n i)))
    (g : ∀ i, ℕ → V i → W i) (h0 : MapTime x e f (fun i => g i 0))
    (step : ∀ (J : Type u) {B : Type} [Fintype B] {y : J → List B}
      (s : J → I) (j : ∀ a, Fin (n (s a))),
      WordTime y (fun a => x (s a)) →
      WordTime y (fun a => marks (j a).val) →
      MapTime y (fun a => e (s a)) (fun a => f (s a)) (fun a => g (s a) (j a).val) →
      MapTime y (fun a => e (s a)) (fun a => f (s a)) (fun a => g (s a) ((j a).val + 1))) :
    MapTime x e f (fun i => g i (n i)) := by
  exact WordTime.foldBounded (WordTime.mul domain codomain) hn
    (fun i r => numericTable (fun j => (f i).rank (g i r ((e i).elem j)))) h0
    (fun i r _ => (numericTable_length _).le) step

/-- Iterate a uniform update of a predicate's table on a fixed numbered domain. -/
theorem TestTime.fold (domain : SizeTime x e) (hn : WordTime x (fun i => marks (n i)))
    (p : ∀ i, ℕ → V i → Prop) (h0 : TestTime x e (fun i => p i 0))
    (step : ∀ (J : Type u) {B : Type} [Fintype B] {y : J → List B}
      (s : J → I) (j : ∀ a, Fin (n (s a))),
      WordTime y (fun a => x (s a)) →
      WordTime y (fun a => marks (j a).val) →
      TestTime y (fun a => e (s a)) (fun a => p (s a) (j a).val) →
      TestTime y (fun a => e (s a)) (fun a => p (s a) ((j a).val + 1))) :
    TestTime x e (fun i => p i (n i)) := by
  exact WordTime.foldBounded domain hn
    (fun i r => List.ofFn (fun j => truthBit (p i r ((e i).elem j)))) h0
    (fun i r _ => (List.length_ofFn _).le) step

#print axioms WordTime.foldBounded
#print axioms MapTime.fold
#print axioms TestTime.fold

end Andreev.Bit
