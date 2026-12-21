import LiteralBound
import TraceKernelBase

/-! At the full interpolation cap, each rejected word forces a row with
no enabled symbol. -/

namespace DG29.Literal

open DG29.Specialize Andreev.Projection
open scoped Classical

private def flip {I : Type} [DecidableEq I] (x : I → Bool) (i : I) : I → Bool :=
  Function.update x i (!(x i))

private theorem flip_twice {I : Type} [DecidableEq I] (i : I) :
    Function.Involutive (fun x : I → Bool => flip x i) := by
  intro x
  funext j
  by_cases h : j = i
  · subst j
    simp [flip]
  · simp [flip, Function.update_noteq h]

private theorem even_of_not_even_flip {I : Type} [Fintype I] [DecidableEq I]
    {x : I → Bool} (h : ¬ evenWord x) (i : I) :
    evenWord (flip x i) := by
  unfold evenWord at h ⊢
  let before := Finset.univ.filter (fun j => x j = true)
  let after := Finset.univ.filter (fun j => flip x i j = true)
  change before.card % 2 ≠ 0 at h
  change after.card % 2 = 0
  cases hx : x i with
  | false =>
    have hi : i ∉ before := by simp [before, hx]
    have hset : after = insert i before := by
      ext j
      by_cases hj : j = i
      · subst j
        simp [after, flip, hx]
      · simp [after, before, flip, hj, Function.update_noteq]
    rw [hset, Finset.card_insert_of_not_mem hi]
    omega
  | true =>
    have hi : i ∈ before := by simp [before, hx]
    have hset : after = before.erase i := by
      ext j
      by_cases hj : j = i
      · subst j
        simp [after, flip, hx]
      · simp [after, before, flip, hj, Function.update_noteq]
    rw [hset]
    have hcard := Finset.card_erase_add_one hi
    omega

variable {I K : Type} [Field K] [Fintype K] {k : ℕ}

private theorem rejected_row (S : K → K → Cell I) (x : I → Bool)
    (hk : Fintype.card K ≤ k + 1)
    (rejected : ¬ ∃ f : BoundedPolynomial K k, Fits S x f) :
    ∃ r, ∀ v, Cell.bit x (S r v) ≠ true := by
  by_contra! h
  choose v hv using h
  obtain ⟨p, hp, eval⟩ :=
    TraceKernel.interpolate (Finset.univ : Finset K)
      (by simpa only [Finset.card_univ] using (Fintype.card_pos : 0 < Fintype.card K)) v
  have cap : p.natDegree ≤ k := by
    rw [Finset.card_univ] at hp
    omega
  apply rejected
  refine ⟨⟨p, cap⟩, fun r => ?_⟩
  change Cell.bit x (S r (p.eval r)) = true
  rw [eval r (Finset.mem_univ _)]
  exact hv r

private theorem closed_row_literal [DecidableEq I] (S : K → K → Cell I)
    {x : I → Bool} {r : K} (closed : ∀ v, Cell.bit x (S r v) ≠ true)
    (i : I) (accepted : ∃ f : BoundedPolynomial K k, Fits S (flip x i) f) :
    ∃ v, S r v = .literal i (!(x i)) := by
  obtain ⟨f, hf⟩ := accepted
  let v := f.val.eval r
  have hw : Cell.bit (flip x i) (S r v) = true := hf r
  have hx := closed v
  cases head : S r v with
  | constant b =>
    rw [head] at hw hx
    exact (hx hw).elim
  | literal j b =>
    rw [head] at hw hx
    change decide (flip x i j = b) = true at hw
    by_cases h : j = i
    · subst j
      have hb : (!(x i)) = b := by simpa [flip] using hw
      exact ⟨v, by rw [head, hb]⟩
    · have hbit : x j = b := by simpa [flip, Function.update_noteq h] using hw
      exact (hx (by simp [Cell.bit, hbit])).elim

/-- At the full interpolation cap, any literal-width representation of
parity must use at least `2^(n-2)` copies of some literal. -/
theorem endpoint_lower {n H k : ℕ} {K : Type} [Field K] [Fintype K]
    (S : K → K → Cell (Fin n)) (small : Width S H) (yes : ComputesEven S k)
    (hn : 2 ≤ n) (hk : Fintype.card K ≤ k + 1) :
    2 ^ (n - 2) ≤ H := by
  let m := n - 2
  let e : Fin n ≃ Fin 1 ⊕ Fin (m + 1) :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_fin, Fintype.card_sum]; dsimp [m]; omega)
  let i₀ : Fin n := e.symm (.inl 0)
  obtain ⟨z, hz⟩ := even_cube 1 m
  let base (a : Fin m → Bool) := z a ∘ e
  let odd (a : Fin m → Bool) := flip (base a) i₀
  have odd_inj : Function.Injective odd := by
    intro a b hab
    apply z.injective
    have same : base a = base b :=
      (flip_twice i₀).injective hab
    funext j
    obtain ⟨i, rfl⟩ := e.surjective j
    exact congrFun same i
  have first_false (a) : base a i₀ = false := by
    change z a (e (e.symm (.inl 0))) = false
    rw [e.apply_symm_apply]
    exact (hz a).2 0
  have first_true (a) : odd a i₀ = true := by simp [odd, flip, first_false]
  have not_even (a) : ¬ evenWord (odd a) :=
    even_flip ((reindex_even e (z a)).mpr (hz a).1) i₀
  have row_exists (a : Fin m → Bool) : ∃ r, ∀ v, Cell.bit (odd a) (S r v) ≠ true :=
    rejected_row S (odd a) hk (fun ha => not_even a ((yes _).mp ha))
  choose row closed using row_exists
  have literal_exists (a : Fin m → Bool) (i : Fin n) :
      ∃ v, S (row a) v = .literal i (!(odd a i)) :=
    closed_row_literal S (closed a) i ((yes _).mpr (even_of_not_even_flip (not_even a) i))
  have row_inj : Function.Injective row := by
    intro a b he
    apply odd_inj
    funext i
    obtain ⟨v, hv⟩ := literal_exists a i
    have hw := closed b v
    rw [← he, hv] at hw
    change decide (odd b i = !(odd a i)) ≠ true at hw
    cases ha : odd a i <;> cases hb : odd b i <;> simp [ha, hb] at hw ⊢
  have places (a : Fin m → Bool) : ∃ v, S (row a) v = .literal i₀ false := by
    simpa [first_true a] using literal_exists a i₀
  choose v hv using places
  let embed : (Fin m → Bool) ↪ Places S i₀ false :=
    ⟨fun a => ⟨(row a, v a), hv a⟩,
      fun a b he => row_inj (congrArg (fun z : Places S i₀ false => z.val.1) he)⟩
  have hcard := Fintype.card_le_of_embedding (embed.trans (small i₀ false).some)
  simpa [m] using hcard

#print axioms endpoint_lower

end DG29.Literal
