import NWTypes

/-! Arithmetic formulas with binary addition and multiplication. Leaves are
0, 1, an indeterminate, or a test of one witness coordinate. The translation
below eliminates alphabet tests in favor of Boolean literals. -/
namespace DG29.NW
open scoped Classical BigOperators
noncomputable section

variable {X I A R : Type} [CommSemiring R]
abbrev Fn (X I A R : Type) [CommSemiring R] := (I → A) → MvPolynomial X R

def test (i : I) (a : A) : Fn X I A R :=
  fun w => if w i = a then 1 else 0

inductive Small : ℕ → Fn X I A R → Prop where
  | zero : Small 1 (fun _ => 0)
  | one : Small 1 (fun _ => 1)
  | input (x : X) : Small 1 (fun _ => MvPolynomial.X x)
  | lit (i : I) (a : A) : Small 1 (test i a)
  | plus {n m : ℕ} {f g : Fn X I A R} (hf : Small n f) (hg : Small m g) :
      Small (n+m) (fun w => f w + g w)
  | times {n m : ℕ} {f g : Fn X I A R} (hf : Small n f) (hg : Small m g) :
      Small (n+m) (fun w => f w * g w)
  | weaken {n m : ℕ} {f : Fn X I A R} (hf : Small n f) (h : n ≤ m) : Small m f

theorem small_sum {J : Type} [Fintype J] {n : ℕ} (f : J → Fn X I A R)
    (h : ∀ j, Small n (f j)) :
    Small (Fintype.card J * n + 1) (fun w => ∑ j : J, f j w) := by
  suffices hh : ∀ s : Finset J, Small (s.card * n + 1) (fun w => ∑ j ∈ s, f j w) from
    hh Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using (Small.zero (X := X) (I := I) (A := A) (R := R))
  | @insert a s ha ih =>
    simp only [Finset.card_insert_of_not_mem ha, Finset.sum_insert ha]
    convert (h a).plus ih using 1
    ring

theorem small_prod {J : Type} [Fintype J] {n : ℕ} (f : J → Fn X I A R)
    (h : ∀ j, Small n (f j)) :
    Small (Fintype.card J * n + 1) (fun w => ∏ j : J, f j w) := by
  suffices hh : ∀ s : Finset J, Small (s.card * n + 1) (fun w => ∏ j ∈ s, f j w) from
    hh Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using (Small.one (X := X) (I := I) (A := A) (R := R))
  | @insert a s ha ih =>
    simp only [Finset.card_insert_of_not_mem ha, Finset.prod_insert ha]
    convert (h a).times ih using 1
    ring

def enc (w : I → A) : I × A → Bool := fun ia => decide (w ia.1 = ia.2)

theorem enc_injective : Function.Injective (enc : (I → A) → I × A → Bool) := by
  intro a b h
  funext i
  have he := congrFun h (i,a i)
  symm
  simpa [enc] using he

theorem Small.recode {n : ℕ} {f : Fn X I A R} (hf : Small n f) :
    ∃ g : Fn X (I × A) Bool R, Small n g ∧ ∀ w, g (enc w) = f w := by
  induction hf with
  | zero => exact ⟨_, .zero, fun _ => rfl⟩
  | one => exact ⟨_, .one, fun _ => rfl⟩
  | input i => exact ⟨_, .input i, fun _ => rfl⟩
  | lit i a => exact ⟨_, .lit (i,a) true, fun w => by simp [test, enc]⟩
  | plus _ _ hf hg =>
    obtain ⟨_,hf,ef⟩ := hf
    obtain ⟨_,hg,eg⟩ := hg
    exact ⟨_,hf.plus hg,fun w => by rw [ef,eg]⟩
  | times _ _ hf hg =>
    obtain ⟨_,hf,ef⟩ := hf
    obtain ⟨_,hg,eg⟩ := hg
    exact ⟨_,hf.times hg,fun w => by rw [ef,eg]⟩
  | weaken _ h ih =>
    obtain ⟨g,hg,e⟩ := ih
    exact ⟨g,hg.weaken h,e⟩

variable [Fintype A] [Fintype I]

def block (i : I) (a : A) : Fn X (I × A) Bool R :=
  fun y => ∏ b : A, test (i,b) (decide (a=b)) y

def guardCode : Fn X (I × A) Bool R :=
  fun y => ∏ i : I, ∑ a : A, block i a y

theorem guard_small :
    Small (Fintype.card I * (Fintype.card A * (Fintype.card A * 1 + 1) + 1) + 1)
      (guardCode : Fn X (I × A) Bool R) := by
  unfold guardCode block
  exact small_prod _ (fun i => small_sum _ (fun a =>
    small_prod _ (fun b => .lit (i,b) (decide (a=b)))))

theorem guard_good (w : I → A) :
    (guardCode (enc w) : MvPolynomial X R) = 1 := by
  apply Finset.prod_eq_one
  intro i _
  rw [Finset.sum_eq_single (w i)]
  · unfold block
    exact Finset.prod_eq_one (fun b _ => by simp [test,enc])
  · intro a _ ha
    exact Finset.prod_eq_zero (Finset.mem_univ a) (by simp [test,enc,Ne.symm ha])
  · simp

theorem guard_bad (y : I × A → Bool) (h : ¬∃ w, enc w = y) :
    (guardCode y : MvPolynomial X R) = 0 := by
  have hx : ∃ i : I, ∀ a : A, ∃ b : A, y (i,b) ≠ decide (a=b) := by
    by_contra! h'
    choose w hw using h'
    exact h ⟨w,funext (fun ⟨i,b⟩ => (hw i b).symm)⟩
  obtain ⟨i,hi⟩ := hx
  refine Finset.prod_eq_zero (Finset.mem_univ i) (Finset.sum_eq_zero ?_)
  intro a _
  obtain ⟨b,hb⟩ := hi a
  exact Finset.prod_eq_zero (Finset.mem_univ b) (by simp [test,hb])

/-- The extension is zero on *every* illegal block vector, in particular
in small characteristic, where counting ones in a block would lose information. -/
theorem boolean_sum [DecidableEq I] [DecidableEq (I × A)] {n : ℕ} {f : Fn X I A R} (hf : Small n f) :
    ∃ g : Fn X (I × A) Bool R,
      Small (Fintype.card I * (Fintype.card A * (Fintype.card A * 1 + 1) + 1) + 1 + n) g ∧
      (∑ y, g y) = ∑ w, f w := by
  obtain ⟨g,hg,he⟩ := hf.recode
  let G : Fn X (I × A) Bool R := fun y => guardCode y * g y
  let E : (I → A) ↪ (I × A → Bool) := ⟨enc,enc_injective⟩
  refine ⟨G,guard_small.times hg,?_⟩
  calc
    ∑ y, G y = ∑ y ∈ Finset.univ.map E, G y := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro y _ h
      have hy : ¬∃ w, enc w = y := by simpa [E] using h
      simp only [G,guard_bad _ hy,zero_mul]
    _ = ∑ w, f w := by
      rw [Finset.sum_map]
      apply Finset.sum_congr rfl
      intro w _
      change guardCode (enc w) * g (enc w) = f w
      rw [guard_good,one_mul,he]

#print axioms enc_injective
#print axioms boolean_sum
end
end DG29.NW
