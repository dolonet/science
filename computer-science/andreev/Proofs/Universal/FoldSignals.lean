import SiteInputs
import TableFold
import SumDomain

namespace Andreev.Bit

private theorem splitTest {I : Type u} {A : Type} [Fintype A] {x : I → List A}
    {V : I → Type} {e : ∀ i, Numbering (V i)} (domain : SizeTime x e)
    {r : ∀ i, V i ⊕ V i → Prop}
    (h : TestTime x (fun i => (e i).sum (e i)) r) :
    TestTime x e (fun i v => r i (.inl v)) ∧ TestTime x e (fun i v => r i (.inr v)) := by
  constructor
  · refine TestTime.build _ domain ?_
    intro J B _ y s v env arg
    exact (h.pull s env).apply (arg.inl (f := fun a => e (s a)))
  · refine TestTime.build _ domain ?_
    intro J B _ y s v env arg
    exact (h.pull s env).apply (ValueTime.inr (domain.pull s env) arg)

/-- Iterate a joint update of two predicate tables on the same numbered domain. -/
theorem TestTime.foldPair {I : Type u} {A : Type} [Fintype A] {x : I → List A}
    {V : I → Type} {e : ∀ i, Numbering (V i)} {n : I → ℕ}
    (domain : SizeTime x e) (hn : WordTime x (fun i => marks (n i)))
    (p q : ∀ i, ℕ → V i → Prop)
    (h0 : TestTime x e (fun i => p i 0)) (g0 : TestTime x e (fun i => q i 0))
    (step : ∀ (J : Type u) {B : Type} [Fintype B] {y : J → List B}
      (s : J → I) (j : ∀ a, Fin (n (s a))),
      WordTime y (fun a => x (s a)) →
      WordTime y (fun a => marks (j a).val) →
      TestTime y (fun a => e (s a)) (fun a => p (s a) (j a).val) →
      TestTime y (fun a => e (s a)) (fun a => q (s a) (j a).val) →
      TestTime y (fun a => e (s a)) (fun a => p (s a) ((j a).val + 1)) ∧
        TestTime y (fun a => e (s a)) (fun a => q (s a) ((j a).val + 1))) :
    TestTime x e (fun i => p i (n i)) ∧ TestTime x e (fun i => q i (n i)) := by
  let r (i : I) (k : ℕ) : V i ⊕ V i → Prop := Sum.elim (p i k) (q i k)
  have both : TestTime x (fun i => (e i).sum (e i)) (fun i => r i (n i)) := by
    refine TestTime.fold (domain.sum domain) hn r
      (TestTime.sumDom (a := fun i => r i 0) domain domain h0 g0) ?_
    intro J B _ y s j env index old
    have size := domain.pull s env
    obtain ⟨hp, hq⟩ := splitTest size old
    obtain ⟨hp', hq'⟩ := step J s j env index hp hq
    exact TestTime.sumDom (a := fun a => r (s a) ((j a).val + 1)) size size hp' hq'
  exact splitTest domain both

#print axioms Andreev.Bit.TestTime.foldPair

end Andreev.Bit
