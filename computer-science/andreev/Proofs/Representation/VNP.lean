import NWFormula
import Mathlib.Algebra.MvPolynomial.CommRing

namespace DG29.NW
open scoped Classical BigOperators
open Andreev.Projection MvPolynomial
noncomputable section

variable {V I R : Type} [Field R]

/-- Binary arithmetic formulas, size measured in leaves. A formula with n
leaves has at most n-1 binary gates. No unbounded-degree gates. -/
inductive Tree : ℕ → MvPolynomial V R → Prop where
  | scalar (a : R) : Tree 1 (C a)
  | var (v : V) : Tree 1 (X v)
  | add {n m : ℕ} {f g : MvPolynomial V R} (hf : Tree n f) (hg : Tree m g) :
      Tree (n+m) (f+g)
  | sub {n m : ℕ} {f g : MvPolynomial V R} (hf : Tree n f) (hg : Tree m g) :
      Tree (n+m) (f-g)
  | mul {n m : ℕ} {f g : MvPolynomial V R} (hf : Tree n f) (hg : Tree m g) :
      Tree (n+m) (f*g)
  | le {n m : ℕ} {f : MvPolynomial V R} (hf : Tree n f) (h : n ≤ m) : Tree m f

theorem Tree.degree_bound {p : MvPolynomial V R} {n : ℕ} (h : Tree n p) :
    p.totalDegree ≤ n := by
  induction h with
  | scalar => simp
  | var => simp
  | add _ _ h₁ h₂ => exact (totalDegree_add _ _).trans (by omega)
  | sub _ _ h₁ h₂ => exact (totalDegree_sub _ _).trans (by omega)
  | mul _ _ h₁ h₂ => exact (totalDegree_mul _ _).trans (Nat.add_le_add h₁ h₂)
  | le _ h ih => exact ih.trans h

def plug (w : I → Bool) : MvPolynomial (V ⊕ I) R →+* MvPolynomial V R :=
  eval₂Hom C (Sum.elim X fun i => if w i then 1 else 0)

theorem Small.to_tree {n : ℕ} {g : Fn V I Bool R} (h : Small n g) :
    ∃ p : MvPolynomial (V ⊕ I) R, Tree (2*n) p ∧ ∀ w, plug w p = g w := by
  induction h with
  | zero => exact ⟨C 0,(Tree.scalar 0).le (by decide),fun _ => by simp⟩
  | one => exact ⟨C 1,(Tree.scalar 1).le (by decide),fun _ => by simp⟩
  | input v =>
    exact ⟨_,(Tree.var (.inl v)).le (by decide),fun w => by simp [plug,eval₂Hom_X']⟩
  | lit i b =>
    cases b
    · refine ⟨_,(Tree.scalar 1).sub (Tree.var (.inr i)),?_⟩
      intro w
      cases hi : w i <;> simp [test,plug,eval₂Hom_X',hi]
    · refine ⟨_,(Tree.var (.inr i)).le (by decide),?_⟩
      intro w
      cases hi : w i <;> simp [test,plug,eval₂Hom_X',hi]
  | plus _ _ ih jh =>
    obtain ⟨f,hf,ef⟩ := ih
    obtain ⟨g,hg,eg⟩ := jh
    rw [mul_add]
    exact ⟨_,hf.add hg,fun w => by rw [map_add,ef,eg]⟩
  | times _ _ ih jh =>
    obtain ⟨f,hf,ef⟩ := ih
    obtain ⟨g,hg,eg⟩ := jh
    rw [mul_add]
    exact ⟨_,hf.mul hg,fun w => by rw [map_mul,ef,eg]⟩
  | weaken _ h ih =>
    obtain ⟨p,hp,e⟩ := ih
    exact ⟨p,hp.le (Nat.mul_le_mul_left _ h),e⟩

/-- A sufficient (formula-based) certificate for VNP. Both the verifier
and the summation bits have the same polynomial upper budget. -/
def Certificate (n : ℕ) (f : MvPolynomial V R) : Prop :=
  ∃ (I : Type) (_inst : Fintype I) (p : MvPolynomial (V ⊕ I) R),
    Fintype.card I ≤ n ∧ Tree n p ∧ p.totalDegree ≤ n ∧ (∑ w, plug w p) = f

theorem size_bounds (q k : ℕ) (h : k < q) :
    ((k+1)+q*(k+2))*q ≤ 64*(q+1)^4 ∧ 2 * leaves q k ≤ 64*(q+1)^4 := by
  constructor
  · have hh : ((k+1)+q*(k+2))*q ≤ ((q+1)+q*(q+2))*q := by
      exact Nat.mul_le_mul_right _ (Nat.add_le_add (by omega)
        (Nat.mul_le_mul_left _ (by omega)))
    apply hh.trans
    ring_nf
    omega
  · have hh : leaves q k ≤ leaves q q := by
      unfold leaves checks
      gcongr
    apply (Nat.mul_le_mul_left 2 hh).trans
    unfold leaves checks
    ring_nf
    omega

theorem certificate_nw (K : Type) [Field K] [Fintype K] (R : Type) [Field R]
    (k : ℕ) (hk : k < Fintype.card K) :
    Certificate (64*(Fintype.card K + 1)^4) (nisanWigderson K R k) := by
  obtain ⟨g,hg,he⟩ := boolean_verifier K k R
  obtain ⟨p,hp,e⟩ := hg.to_tree
  obtain ⟨ha,hb⟩ := size_bounds _ _ hk
  refine ⟨Idx K k × K, inferInstance, p, ?_, hp.le hb, hp.degree_bound.trans hb, ?_⟩
  · simpa only [Idx,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin] using ha
  · rw [← he]
    exact Finset.sum_congr (by ext w; simp) fun w _ => e w

/-- Sufficient family criterion via arithmetic formulas (a special case of
circuits), including the number of source variables in the same bound. -/
def FormulaVNP (R : Type) [Field R] (vars : ℕ → Type) [∀ i, Fintype (vars i)]
    (f : ∀ i, MvPolynomial (vars i) R) : Prop :=
  ∃ c d : ℕ, ∀ i : ℕ, Fintype.card (vars i) ≤ c*(i+1)^d ∧
    Certificate (c*(i+1)^d) (f i)

theorem Certificate.mono {f : MvPolynomial V R} {n m : ℕ}
    (h : Certificate n f) (h' : n ≤ m) : Certificate m f := by
  obtain ⟨I,ht,p,hi,hp,hd,he⟩ := h
  exact ⟨I,ht,p,hi.trans h',hp.le h',hd.trans h',he⟩

theorem family_nw (K : ℕ → Type) [∀ i, Field (K i)] [∀ i, Fintype (K i)]
    (R : Type) [Field R] (k : ℕ → ℕ) (hk : ∀ i, k i < Fintype.card (K i))
    {c d : ℕ} (size : ∀ i, Fintype.card (K i) ≤ c*(i+1)^d) :
    FormulaVNP R (fun i => K i × K i) (fun i => nisanWigderson (K i) R (k i)) := by
  refine ⟨64*(c+1)^4, d*4, fun i => ?_⟩
  let q := Fintype.card (K i)
  have he : q+1 ≤ (c+1)*(i+1)^d := by
    have := size i
    have hpos : 0 < (i+1)^d := pow_pos (by omega) _
    rw [add_mul,one_mul]
    dsimp only [q]
    omega
  have hb : 64*(q+1)^4 ≤ 64*(c+1)^4 * (i+1)^(d*4) := by
    rw [pow_mul,mul_assoc,← mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left he _)
  refine ⟨?_, (certificate_nw (K i) R _ (hk i)).mono hb⟩
  rw [Fintype.card_prod]
  apply le_trans _ hb
  change q * q ≤ _
  ring_nf
  omega

#print axioms Small.to_tree
#print axioms Tree.degree_bound
#print axioms certificate_nw
#print axioms family_nw
end
end DG29.NW
