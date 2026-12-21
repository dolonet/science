import LiteralCells
import LiteralCollisions
import ParityCube

namespace DG29.Literal
open DG29.Specialize Andreev.Projection Polynomial
open scoped Classical
noncomputable section

variable {I A J K : Type} [Field K] {k H : ℕ} (S : K → K → Cell I)

theorem determined [DecidableEq I] {x y : I → Bool} {f : BoundedPolynomial K k}
    (iso : Isolated S x k) (hx : Fits S x f) (hy : Fits S y f) : x = y := by
  funext i
  obtain ⟨a,ha⟩ := must_use S iso hx i
  have he := hy a
  rw [ha] at he
  exact ((decide_eq_true_iff _).mp he).symm

/-- Select one cell used by a witness at each sensitive coordinate.
The selected cells are on different rows, even though no such property
is required of the original literal substitution. -/
theorem sensitive_bound [Fintype A] [Nonempty A] [Fintype J] [DecidableEq I]
    (small : Width S H) (z : A ↪ (I → Bool)) (j : J ↪ I) (b : J → Bool)
    (fixed : ∀ a i, z a (j i) = b i) (hp : ∀ a, ∃ f : BoundedPolynomial K k, Fits S (z a) f)
    (hi : ∀ a, Isolated S (z a) k) :
    Fintype.card J * Fintype.card A ≤
      H * (Fintype.card J + (Fintype.card A - 1) * k) := by
  choose f hf using hp
  have use (i : J) (a : A) :
      ∃ x : K, S x ((f a).val.eval x) = .literal (j i) (b i) := by
    rw [← fixed a i]
    exact must_use S (hi a) (hf a) _
  choose row hrow using use
  have rowinj (a : A) : Function.Injective (fun i => row i a) := by
    intro i l he
    have hh := hrow i a
    change row i a = row l a at he
    rw [he,hrow] at hh
    exact j.injective (Cell.literal.inj hh.symm).1
  let pos (i : J) (a : A) : Places S (j i) (b i) :=
    ⟨(row i a, (f a).val.eval (row i a)),hrow i a⟩
  let v (i : J) (a : A) := (small (j i) (b i)).some (pos i a)
  apply literalCollisionBound v
  intro a d had
  let P := Finset.univ.filter (fun i => v i a = v i d)
  by_contra! h
  apply had
  have eq : f a = f d := by
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _
      (f := fun i : ↥P => row i.val a) ((rowinj a).comp Subtype.val_injective)
    · intro i
      have hh := (small (j i.val) (b i.val)).some.injective
        (show v i.val a = v i.val d from (Finset.mem_filter.mp i.property).2)
      have hr : row i.val a = row i.val d := congrArg (fun p => p.val.1) hh
      have hv : (f a).val.eval (row i.val a) = (f d).val.eval (row i.val d) :=
        congrArg (fun p => p.val.2) hh
      rw [eval_sub, sub_eq_zero, hv,hr]
    · rw [Fintype.card_coe]
      have hd : ((f a).val - (f d).val).natDegree ≤ k := by
        simpa only [max_self] using natDegree_sub_le_of_le (f a).property (f d).property
      exact lt_of_le_of_lt hd h
  exact z.injective (determined S (hi a) (hf a) (eq.symm ▸ hf d))

def ComputesEven [Fintype I] (k : ℕ) :=
  ∀ x : I → Bool, (∃ f : BoundedPolynomial K k, Fits S x f) ↔ evenWord x

theorem reindex_even [Fintype I] [Fintype J] (e : I ≃ J) (z : J → Bool) :
    evenWord (z ∘ e) ↔ evenWord z := by
  have he : (Finset.univ.filter (fun i : I => z (e i) = true)).card =
      (Finset.univ.filter (fun j => z j = true)).card := by
    rw [← Fintype.card_subtype,← Fintype.card_subtype]
    exact Fintype.card_congr (Equiv.subtypeEquiv e (fun _ => Iff.rfl))
  unfold evenWord
  simp only [Function.comp_apply,he]

/-- l fixed zero coordinates and m+1 remaining coordinates give 2^m
even words. Only a yes/no equivalence is required. -/
theorem parity_bound [Fintype I] (small : Width S H) (yes : ComputesEven S k)
    (l m : ℕ) (n : Fintype.card I = l + (m+1)) :
    l * 2^m ≤ H * (l + (2^m-1)*k) := by
  let e : I ≃ Fin l ⊕ Fin (m+1) := Fintype.equivOfCardEq (by simp [n])
  obtain ⟨z,hz⟩ := even_cube l m
  let w : (Fin m → Bool) ↪ (I → Bool) :=
    ⟨fun a => z a ∘ e,fun a b he => z.injective (by
      funext i; obtain ⟨j,rfl⟩ := e.surjective i; exact congrFun he j)⟩
  let j : Fin l ↪ I := ⟨fun i => e.symm (.inl i),
    e.symm.injective.comp Sum.inl_injective⟩
  have fixed (a : Fin m → Bool) (i : Fin l) : w a (j i) = false := by
    change z a (e (e.symm (.inl i))) = false
    rw [e.apply_symm_apply]
    exact (hz a).2 i
  have he (a) : evenWord (w a) := (reindex_even e _).mpr (hz a).1
  have iso (a) : Isolated S (w a) k :=
    fun i hf => even_flip (he a) i ((yes _).mp hf)
  have hh := sensitive_bound S small w j (fun _ => false) fixed
    (fun a => (yes _).mpr (he a)) iso
  simpa using hh

theorem once_lower [Fintype I] (small : Width S 1) (yes : ComputesEven S k) :
    Fintype.card I - 2 ≤ k := by
  by_cases hn : Fintype.card I < 2
  · omega
  have := parity_bound S small yes (Fintype.card I - 2) 1 (by omega)
  omega

#print axioms determined
#print axioms sensitive_bound
#print axioms parity_bound
#print axioms once_lower
end
end DG29.Literal
