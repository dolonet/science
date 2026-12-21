import WordTime
import StreamMachine

namespace Andreev.Bit

open Polynomial

variable {I : Type*} {A B S : Type} [Fintype A] [Fintype B] [Fintype S]

theorem stream_bound (δ : S → A → S × List B) (φ : S → List B) :
    ∃ c : ℕ, ∀ (s : S) (xs : List A), (streamEval s δ φ xs).length ≤ c * (xs.length + 1) := by
  obtain ⟨c, hc⟩ := (Set.finite_range
    (fun p : S × A => (δ p.1 p.2).2.length)).bddAbove
  obtain ⟨d, hd⟩ := (Set.finite_range (fun s => (φ s).length)).bddAbove
  refine ⟨c+d, ?_⟩
  intro s xs
  induction xs generalizing s with
  | nil =>
    simp only [streamEval, List.length_nil, zero_add, mul_one]
    exact (hd (Set.mem_range_self s)).trans (Nat.le_add_left _ _)
  | cons a xs ih =>
    have step : (δ s a).2.length ≤ c := hc (Set.mem_range_self (s,a))
    have := ih (δ s a).1
    rw [streamEval, List.length_append, List.length_cons, Nat.mul_succ]
    omega

theorem WordTime.stream (x : I → List A) (s : S) (δ : S → A → S × List B) (φ : S → List B) :
    WordTime x (fun t => streamEval s δ φ (x t)) := by
  obtain ⟨c,hc⟩ := stream_bound δ φ
  refine ⟨streamMachine s δ φ, streamMachineStackFintype s δ φ,
    Equiv.refl A, Equiv.refl B, C (c+2) * (X+1), ?_⟩
  intro t
  have hi {T : Type} (w : List T) : w.map (Equiv.refl T) = w := List.map_id w
  erw [hi (x t), hi (streamEval s δ φ (x t)).reverse]
  simp only [eval_mul, eval_C, eval_add, eval_X, eval_one]
  let r := streamMachine_outputs s δ φ (x t)
  exact ⟨(hc s _).trans (Nat.mul_le_mul_right _ (by omega)),
    ⟨⟨r.toEvalsTo,r.steps_le_m.trans (Nat.mul_le_mul_right _ (show 2 ≤ c+2 by omega))⟩⟩⟩

theorem WordTime.bind (x : I → List A) (f : A → List B) :
    WordTime x (fun t => (x t).bind f) := by
  refine (WordTime.stream x () (fun _ a => ((),f a)) (fun _ => [])).congr
    (fun _ => rfl) ?_
  intro t
  induction x t with
  | nil => rfl
  | cons a xs ih => simp only [streamEval, List.cons_bind, ih]

theorem WordTime.map (x : I → List A) (f : A → B) :
    WordTime x (fun t => (x t).map f) := by
  refine (WordTime.bind x (fun a => [f a])).congr (fun _ => rfl) ?_
  intro t
  induction x t with
  | nil => rfl
  | cons a xs ih => simp [ih]

theorem WordTime.filterMap (x : I → List A) (f : A → Option B) :
    WordTime x (fun t => (x t).filterMap f) := by
  refine (WordTime.bind x (fun a => (f a).toList)).congr (fun _ => rfl) ?_
  intro t
  induction x t with
  | nil => rfl
  | cons a xs ih => cases h : f a <;> simp [h,ih]

theorem WordTime.suffix (x : I → List A) (v : List A) :
    WordTime x (fun t => x t ++ v) := by
  refine (WordTime.stream x () (fun _ a => ((),[a])) (fun _ => v)).congr
    (fun _ => rfl) ?_
  intro t
  induction x t with
  | nil => rfl
  | cons a xs ih => simp [streamEval,ih]

theorem WordTime.fixed (x : I → List A) (v : List B) :
    WordTime x (fun _ => v) := by
  refine (WordTime.stream x () (fun _ _ => ((),[])) (fun _ => v)).congr
    (fun _ => rfl) ?_
  intro t
  induction x t with
  | nil => rfl
  | cons _ xs ih => simp [streamEval,ih]

private def keepStack (A : Type) [Fintype A] : Turing.FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ := fun _ => A
  Λ := Unit
  main := ()
  σ := Unit
  initialState := ()
  Γk₀Fin := inferInstanceAs (Fintype A)
  m := fun _ => .halt

theorem WordTime.reverse (x : I → List A) : WordTime x (fun t => (x t).reverse) := by
  refine ⟨keepStack A, fun _ => inferInstanceAs (Fintype A),
    Equiv.refl A, Equiv.refl A, X+1, ?_⟩
  intro t
  simp only [List.length_reverse, List.reverse_reverse, eval_add, eval_X, eval_one]
  exact ⟨by omega, ⟨⟨⟨1,rfl⟩,by change 1 ≤ (x t).length + 1; omega⟩⟩⟩

theorem WordTime.prefix (x : I → List A) (v : List A) :
    WordTime x (fun t => v ++ x t) := by
  refine ((WordTime.reverse x).trans ((WordTime.suffix _ v.reverse).trans
    (WordTime.reverse _))).congr (fun _ => rfl) ?_
  intro t
  simp

#print axioms stream_bound
#print axioms WordTime.stream
#print axioms WordTime.bind
#print axioms WordTime.map
#print axioms WordTime.filterMap
#print axioms WordTime.suffix
#print axioms WordTime.fixed
#print axioms WordTime.reverse
#print axioms WordTime.prefix

end Andreev.Bit
