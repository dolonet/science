import TickOrder
import FreeMeet

namespace Andreev.Bit

open Andreev.Word

variable {V : Type} [DecidableEq V] {R : V → Finset V} {S : Finset V}

def due (e : Numbering V) (R : V → Finset V) (S : Finset V) (j : ℕ) (p : V × V) :=
  p.1 ∈ S ∧ p.2 ∈ S ∧ meetTick e R p = j

noncomputable def meetStep (e : Numbering V) (h : Light R S) (j : ℕ)
    (m : V × V → V) (p : V × V) : V := by
  classical
  exact if hp : due e R S j p then
    e.first (freeMeet R S (meetTick e R) m p)
      (freeMeet_exists h (meetTick_order e R) m p hp.1 hp.2.1)
    else m p

noncomputable def meetState (e : Numbering V) (h : Light R S) : ℕ → V × V → V
  | 0 => Prod.fst
  | j+1 => meetStep e h j (meetState e h j)

theorem freeMeet_congr {k : V × V → ℕ} {m g : V × V → V} {p : V × V} {t : V}
    (h : freeMeet R S k m p t) (same : ∀ a, k a < k p → g a = m a) :
    freeMeet R S k g p t := by
  have eq (b : V → V × V) :
      (S.filter fun z => k (b z) < k p ∧ g (b z) = t) =
      (S.filter fun z => k (b z) < k p ∧ m (b z) = t) := by
    refine Finset.filter_congr (fun z _ => ?_)
    exact and_congr_right (fun hz => by rw [same _ hz])
  unfold freeMeet
  rw [eq (fun z => (p.1,z)),eq (fun z => (z,p.2))]
  exact h

theorem meetState_correct (e : Numbering V) (h : Light R S) :
    Balanced R S (fun x y => meetState e h (meetTicks e) (x,y)) := by
  have before (j : ℕ) (a : V × V) (ha : meetTick e R a < j) :
      meetState e h (j+1) a = meetState e h j a := by
    have hh : ¬ due e R S j a := fun hh => ha.ne hh.2.2
    rw [meetState,meetStep,dif_neg hh]
  have ok (j : ℕ) (p : V × V) (ha : p.1 ∈ S) (hb : p.2 ∈ S) (hp : meetTick e R p < j) :
      freeMeet R S (meetTick e R) (meetState e h j) p (meetState e h j p) := by
    induction j with
    | zero => omega
    | succ j ih =>
      apply freeMeet_congr (m := meetState e h j) _ (fun a hlt =>
        before j a (hlt.trans_le (Nat.le_of_lt_succ hp)))
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hp) with hlt | he
      · rw [before j p hlt]
        exact ih hlt
      · have hd : due e R S j p := ⟨ha,hb,he⟩
        rw [show meetState e h (j+1) p = meetStep e h j (meetState e h j) p from rfl,
          meetStep,dif_pos hd]
        exact e.first_spec _ _
  exact balanced_of_freeMeet (meetTick_injective e R)
    (fun p ha hb => ok (meetTicks e) p ha hb (meetTick_lt e R p))

#print axioms due
#print axioms meetStep
#print axioms meetState
#print axioms freeMeet_congr
#print axioms meetState_correct

end Andreev.Bit
