import CubeDegree

namespace Andreev.Modular

variable {I K : Type} [DecidableEq I] [Fintype I] [Field K]

theorem Represents.mono {d e : ℕ} {f : Finset I → K}
    (h : Represents d f) (hde : d ≤ e) : Represents e f := by
  obtain ⟨c, hc, rfl⟩ := h
  exact ⟨c, fun s hs => hc s (lt_of_le_of_lt hde hs), rfl⟩

theorem Represents.add {d : ℕ} {f g : Finset I → K}
    (hf : Represents d f) (hg : Represents d g) :
    Represents d (fun x => f x + g x) := by
  obtain ⟨c, hc, rfl⟩ := hf
  obtain ⟨b, hb, rfl⟩ := hg
  refine ⟨fun s => c s + b s, fun s hs => by simp [hc s hs, hb s hs], ?_⟩
  funext x
  simp only [series, add_mul, Finset.sum_add_distrib]

/-- Group a finite sum of weighted pieces by their supports. -/
theorem Represents.sum_pieces {T : Type*} (u : Finset T) {d : ℕ}
    (a : T → K) (S : T → Finset I)
    (h : ∀ t ∈ u, a t ≠ 0 → (S t).card ≤ d) :
    Represents d (fun x => ∑ t ∈ u, a t * piece (S t) x) := by
  refine ⟨fun s => ∑ t ∈ u, if S t = s then a t else 0, ?_, ?_⟩
  · intro s hs
    apply Finset.sum_eq_zero
    intro t ht
    split_ifs with hts
    · by_contra ha
      exact (not_lt_of_ge (hts ▸ h t ht ha)) hs
    · rfl
  · funext x
    unfold series
    simp only [Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro t _
    rw [Finset.sum_ite_eq]
    simp

theorem Represents.smul_piece {d : ℕ} (a : K) (s : Finset I)
    (h : a ≠ 0 → s.card ≤ d) : Represents d (fun x => a * piece s x) := by
  simpa using
    (Represents.sum_pieces ({()} : Finset Unit) (fun _ => a) (fun _ => s)
      (fun _ _ => h))

theorem Represents.sum {T : Type*} (u : Finset T) {d : ℕ}
    {f : T → Finset I → K} (h : ∀ t ∈ u, Represents d (f t)) :
    Represents d (fun x => ∑ t ∈ u, f t x) := by
  classical
  induction u using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => 0, fun _ _ => rfl, by funext x; simp [series]⟩
  | @insert t u ht ih =>
    simp only [Finset.sum_insert ht]
    exact (h t (Finset.mem_insert_self _ _)).add
      (ih fun s hs => h s (Finset.mem_insert_of_mem hs))

theorem Represents.mul {d e : ℕ} {f g : Finset I → K}
    (hf : Represents d f) (hg : Represents e g) :
    Represents (d + e) (fun x => f x * g x) := by
  obtain ⟨c, hc, rfl⟩ := hf
  obtain ⟨b, hb, rfl⟩ := hg
  have h := Represents.sum_pieces (d := d + e)
    (Finset.univ : Finset (Finset I × Finset I)) (fun p => c p.1 * b p.2)
    (fun p => p.1 ∪ p.2) (by
      intro p _ hp
      obtain ⟨hs, ht⟩ := mul_ne_zero_iff.mp hp
      exact (Finset.card_union_le _ _).trans
        (Nat.add_le_add (le_of_not_gt (fun h => hs (hc _ h)))
          (le_of_not_gt (fun h => ht (hb _ h)))))
  have heq : (fun x => ∑ p : Finset I × Finset I,
      (c p.1 * b p.2) * piece (p.1 ∪ p.2) x) =
      fun x => series c x * series b x := by
    funext x
    rw [Fintype.sum_prod_type, series, series, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro s _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    rw [← piece_mul]
    ac_rfl
  rwa [heq] at h

theorem Deg.represents {d : ℕ} {f : Finset I → K} (h : Deg I K d f) :
    Represents d f := by
  induction h with
  | const a =>
    simpa [piece] using
      (Represents.smul_piece (d := 0) a (∅ : Finset I) (by simp))
  | var i =>
    simpa [bit, piece] using
      (Represents.smul_piece (d := 1) (1 : K) ({i} : Finset I) (by simp))
  | add _ _ hf hg => exact hf.add hg
  | mul _ _ hf hg => exact hf.mul hg
  | le _ hde hf => exact hf.mono hde

#print axioms Andreev.Modular.Represents.add
#print axioms Andreev.Modular.Represents.sum_pieces
#print axioms Andreev.Modular.Represents.smul_piece
#print axioms Andreev.Modular.Represents.sum
#print axioms Andreev.Modular.Represents.mul
#print axioms Andreev.Modular.Deg.represents

end Andreev.Modular
