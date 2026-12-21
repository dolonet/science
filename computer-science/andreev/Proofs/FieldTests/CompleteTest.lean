import NoRemainder
import CancelTop

namespace Andreev.Trace

open Polynomial

variable {K : Type} [Field K] [Fintype K] {p h : ℕ} [Fact p.Prime] [CharP K p]

theorem pass_delta (hq : Fintype.card K = p^h) (C G : K[X]) :
    Pass p h C (delta p C G) := by
  intro x hx
  have hp := (Fact.out : p.Prime).pos
  have he : (delta p C G).eval x / C.eval x ^ p =
      (G.eval x / C.eval x)^p - G.eval x / C.eval x := by
    simp only [delta, eval_sub, eval_pow, eval_mul, div_pow]
    rw [sub_div]
    congr 1
    have hpow : C.eval x ^ p = C.eval x ^ (p-1) * C.eval x := by
      rw [← pow_succ, Nat.sub_add_cancel hp]
    rw [hpow, mul_div_mul_left _ _ (pow_ne_zero _ hx)]
  rw [he]
  exact tr_pow_sub hq _

theorem Pass.sub {C N M : K[X]} (a : Pass p h C N) (b : Pass p h C M) :
    Pass p h C (N-M) := by
  intro x hx
  rw [eval_sub, sub_div, tr_sub, a x hx, b x hx, sub_self]

theorem delta_injective {C G H : K[X]} (hc : 0 < C.natDegree)
    (hg : G.natDegree < C.natDegree) (hh : H.natDegree < C.natDegree)
    (he : delta p C G = delta p C H) : G = H := by
  apply sub_eq_zero.mp
  by_contra hn
  have hs := delta_degree (p := p) C (G-H) hn
    ((natDegree_sub_le _ _).trans_lt (max_lt hg hh))
  rw [delta_sub, he, sub_self, natDegree_zero] at hs
  have hp : 0 < (p-1)*C.natDegree := Nat.mul_pos
    (Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt) hc
  omega

/-- The complete trace test, with t = ceil(h/2) and
the degree limit p^floor((h-1)/2). -/
theorem complete_test (hq : Fintype.card K = p^h) (hh : 2 ≤ h)
    (C N : K[X]) (hc : 0 < C.natDegree) (bound : C.natDegree ≤ p^((h-1)/2))
    (hn : N.natDegree < p*C.natDegree) :
    Pass p h C N ↔ ∃! G : K[X], G.natDegree < C.natDegree ∧ N = delta p C G := by
  constructor
  · intro test
    obtain ⟨G,hG,hr⟩ := cancel_top (p := p) C N hc hn
    have pass := test.sub (pass_delta hq C G)
    let t := (h+1)/2
    let u := h/2
    have he : h = t + u := by dsimp [t,u]; omega
    have hp := (Fact.out : p.Prime).pos
    have ha : p*C.natDegree ≤ p^t := by
      rw [show t = (h-1)/2 + 1 by dsimp [t]; omega, pow_succ']
      exact Nat.mul_le_mul_left _ bound
    have hb : C.natDegree ≤ p^u :=
      bound.trans (Nat.pow_le_pow_right hp (by dsimp [u]; omega))
    rw [he] at hq pass
    have hz := no_remainder hq (by dsimp [t]; omega) (by dsimp [u]; omega) hc ha hb hr pass
    have eq := sub_eq_zero.mp hz
    refine ⟨G, ⟨hG,eq⟩, ?_⟩
    rintro H ⟨hH,eqH⟩
    exact delta_injective hc hH hG (eqH.symm.trans eq)
  · rintro ⟨G,⟨_,rfl⟩,_⟩
    exact pass_delta hq C G

#print axioms pass_delta
#print axioms Pass.sub
#print axioms delta_injective
#print axioms complete_test

end Andreev.Trace
