import TickOrder
import ExactFree

namespace Andreev.Bit

open Andreev.ExactRoute

variable {V : Type} [DecidableEq V] {R : V → Finset V} {S : Finset V}

def twelveDue (e : Numbering V) (R : V → Finset V) (S : Finset V) (j : ℕ) (p : V × V) :=
  p.1 ∈ S ∧ p.2 ∈ S ∧ meetTick e R p = j

noncomputable def twelveStep (e : Numbering V) (h : Light R S) (j : ℕ)
    (m : V × V → V) (p : V × V) : V := by
  classical
  exact if hp : twelveDue e R S j p then
    e.first (freeTwelve R S (meetTick e R) m p)
      (freeTwelve_exists h (meetTick_order e R) m p hp.1 hp.2.1)
    else m p

noncomputable def twelveState (e : Numbering V) (h : Light R S) : ℕ → V × V → V
  | 0 => Prod.fst
  | j+1 => twelveStep e h j (twelveState e h j)

theorem freeTwelve_congr {k : V × V → ℕ} {m g : V × V → V} {p : V × V} {t : V}
    (h : freeTwelve R S k m p t) (same : ∀ a, k a < k p → g a = m a) :
    freeTwelve R S k g p t := by
  have eq (b : V → V × V) :
      (S.filter fun z => k (b z) < k p ∧ g (b z) = t) =
      (S.filter fun z => k (b z) < k p ∧ m (b z) = t) := by
    refine Finset.filter_congr (fun z _ => ?_)
    exact and_congr_right (fun hz => by rw [same _ hz])
  unfold freeTwelve
  rw [eq (fun z => (p.1,z)),eq (fun z => (z,p.2))]
  exact h

theorem twelveState_correct (e : Numbering V) (h : Light R S) :
    Balanced R S (fun x y => twelveState e h (meetTicks e) (x,y)) := by
  have before (j : ℕ) (a : V × V) (ha : meetTick e R a < j) :
      twelveState e h (j+1) a = twelveState e h j a := by
    have hh : ¬ twelveDue e R S j a := fun hh => ha.ne hh.2.2
    rw [twelveState,twelveStep,dif_neg hh]
  have ok (j : ℕ) (p : V × V) (ha : p.1 ∈ S) (hb : p.2 ∈ S) (hp : meetTick e R p < j) :
      freeTwelve R S (meetTick e R) (twelveState e h j) p (twelveState e h j p) := by
    induction j with
    | zero => omega
    | succ j ih =>
      apply freeTwelve_congr (m := twelveState e h j) _ (fun a hlt =>
        before j a (hlt.trans_le (Nat.le_of_lt_succ hp)))
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hp) with hlt | he
      · rw [before j p hlt]
        exact ih hlt
      · have hd : twelveDue e R S j p := ⟨ha,hb,he⟩
        rw [show twelveState e h (j+1) p = twelveStep e h j (twelveState e h j) p from rfl,
          twelveStep,dif_pos hd]
        exact e.first_spec _ _
  exact balanced_of_freeTwelve (meetTick_injective e R)
    (fun p ha hb => ok (meetTicks e) p ha hb (meetTick_lt e R p))

#print axioms twelveDue
#print axioms twelveStep
#print axioms twelveState
#print axioms freeTwelve_congr
#print axioms twelveState_correct

end Andreev.Bit
