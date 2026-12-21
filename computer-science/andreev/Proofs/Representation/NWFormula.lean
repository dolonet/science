import NWTranscript
import OneHot

namespace DG29.NW
open scoped Classical BigOperators
open Andreev.Projection
noncomputable section

variable {X I A R : Type} [CommSemiring R] [Fintype A]

theorem local_step (i j k : I) (f : A → A → A) :
    Small (Fintype.card A * (Fintype.card A * 3 + 1) + 1)
      (fun w : I → A => if w k = f (w i) (w j) then (1 : MvPolynomial X R) else 0) := by
  let g (a b : A) : Fn X I A R := fun w =>
    test i a w * (test j b w * test k (f a b) w)
  have he : (fun w : I → A => if w k = f (w i) (w j) then (1 : MvPolynomial X R) else 0) =
      fun w => ∑ a, ∑ b, g a b w := by
    funext w
    rw [Finset.sum_eq_single (w i)]
    · rw [Finset.sum_eq_single (w j)]
      · simp [g,test]
      · intro b _ hb
        simp [g,test,Ne.symm hb]
      · simp
    · intro a _ ha
      apply Finset.sum_eq_zero
      intro b _
      simp [g,test,Ne.symm ha]
    · simp
  rw [he]
  exact small_sum _ (fun a => small_sum _ (fun b =>
    (Small.lit i a).times ((Small.lit j b).times (Small.lit k (f a b)))))

theorem local_output (i : I) (x : A → X) :
    Small (Fintype.card A * 2 + 1)
      (fun w : I → A => (MvPolynomial.X (x (w i)) : MvPolynomial X R)) := by
  let g (a : A) : Fn X I A R := fun w => test i a w * MvPolynomial.X (x a)
  have he : (fun w : I → A => (MvPolynomial.X (x (w i)) : MvPolynomial X R)) =
      fun w => ∑ a, g a w := by
    funext w
    simp [g,test,ite_mul]
  rw [he]
  exact small_sum _ (fun a => (Small.lit i a).times (Small.input (x a)))

variable (K : Type) [Field K] [Fintype K] (k : ℕ) (R : Type) [CommSemiring R]

def checks (q k : ℕ) := (q * 1 + 1) +
  (q * ((k+1) * (q * (q * 3 + 1) + 1) + 1) + 1) + (q * (q * 2 + 1) + 1)
def leaves (q k : ℕ) :=
  ((k+1)+q*(k+2)) * (q * (q * 1 + 1) + 1) + 1 + checks q k

theorem small_checks :
    Small (checks (Fintype.card K) k)
      (fun w : Witness K k => if Valid K k w then output K k R w else 0) := by
  let init : Fn (K × K) (Idx K k) K R :=
    fun w => ∏ x : K, test (.inr (x,0)) 0 w
  let steps : Fn (K × K) (Idx K k) K R := fun w =>
    ∏ x : K, ∏ i : Fin (k+1), if w (.inr (x,i.succ)) =
      w (.inr (x,i.castSucc)) + w (.inl i) * x ^ (i : ℕ) then 1 else 0
  let q := Fintype.card K
  have ha : Small (q * 1 + 1) init := small_prod _
    (fun x => .lit (.inr (x,0)) 0)
  have hb : Small (q * ((k+1) * (q * (q * 3 + 1) + 1) + 1) + 1) steps := by
    have hstep (x : K) :
        Small (Fintype.card (Fin (k+1)) * (q * (q * 3 + 1) + 1) + 1)
          (fun w : Witness K k => ∏ i : Fin (k+1), if w (.inr (x,i.succ)) =
            w (.inr (x,i.castSucc)) + w (.inl i) * x ^ (i : ℕ)
            then (1 : MvPolynomial (K × K) R) else 0) :=
      small_prod _ (fun i => local_step (.inr (x,i.castSucc)) (.inl i)
        (.inr (x,i.succ)) (fun a b => a + b*x^(i:ℕ)))
    simp only [Fintype.card_fin] at hstep
    exact small_prod _ hstep
  have hc : Small (q * (q * 2 + 1) + 1) (output K k R) :=
    small_prod _ (fun x => local_output (.inr (x,Fin.last (k+1))) (fun b => (x,b)))
  have he : (fun w => if Valid K k w then output K k R w else 0) =
      fun w => init w * steps w * output K k R w := by
    funext w
    by_cases hw : Valid K k w
    · simp [init,steps,test,hw,hw.1,hw.2]
    · rw [if_neg hw]
      rcases not_and_or.mp hw with hh | hh
      · obtain ⟨x,hx⟩ := not_forall.mp hh
        have h0 : init w = 0 := Finset.prod_eq_zero (Finset.mem_univ x) (by simp [test,hx])
        rw [h0,zero_mul,zero_mul]
      · obtain ⟨x,hx⟩ := not_forall.mp hh
        obtain ⟨i,hi⟩ := not_forall.mp hx
        have h0 : steps w = 0 := Finset.prod_eq_zero (Finset.mem_univ x)
          (Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi))
        rw [h0,mul_zero,zero_mul]
  rw [he]
  exact (ha.times hb).times hc

theorem boolean_verifier :
    ∃ g : Fn (K × K) (Idx K k × K) Bool R,
    Small (leaves (Fintype.card K) k) g ∧
    (∑ y, g y) = nisanWigderson K R k := by
  obtain ⟨g,hg,he⟩ := boolean_sum (small_checks K k R)
  refine ⟨g,?_,he.trans (transcript_identity K k R)⟩
  simpa only [leaves,Idx,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin] using hg

#print axioms small_checks
#print axioms boolean_verifier
end
end DG29.NW
