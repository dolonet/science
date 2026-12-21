import MeetOrder
import InterCard
import ProductNumber

namespace Andreev.Bit

variable {V : Type} [DecidableEq V]

theorem meetTick_injective (e : Numbering V) (R : V → Finset V) :
    Function.Injective (meetTick e R) := by
  intro a b h
  have rankEq := congrArg (fun t : ℕ => t % (e.prod e).size) h
  change meetTick e R a % (e.prod e).size = meetTick e R b % (e.prod e).size at rankEq
  simp only [meetTick, Nat.mul_add_mod, Nat.mod_eq_of_lt ((e.prod e).rank _).isLt] at rankEq
  exact (e.prod e).elem.symm.injective (Fin.ext rankEq)

private theorem meetTick_lt_of_card_le (e : Numbering V) (R : V → Finset V)
    (p : V × V) {k : ℕ} (h : (R p.1 ∩ R p.2).card ≤ k) :
    meetTick e R p < (e.prod e).size * (k + 1) := by
  unfold meetTick
  rw [Nat.mul_succ]
  exact Nat.lt_of_lt_of_le
    (Nat.add_lt_add_left ((e.prod e).rank p).isLt _)
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ h) _)

theorem meetTick_lt (e : Numbering V) (R : V → Finset V) (p : V × V) :
    meetTick e R p < meetTicks e := by
  letI : Fintype V := Fintype.ofEquiv _ e.elem
  have sizeEq : Fintype.card V = e.size :=
    (Fintype.card_congr e.elem).symm.trans (Fintype.card_fin _)
  exact meetTick_lt_of_card_le e R p (sizeEq ▸ Finset.card_le_univ _)

theorem meetTick_order (e : Numbering V) (R : V → Finset V) (a b : V × V)
    (h : meetTick e R a < meetTick e R b) :
    (R a.1 ∩ R a.2).card ≤ (R b.1 ∩ R b.2).card := by
  by_contra hn
  have cardLt := Nat.lt_of_not_ge hn
  have hb := meetTick_lt_of_card_le e R b (Nat.le_refl _)
  have ha : (e.prod e).size * (R a.1 ∩ R a.2).card ≤ meetTick e R a :=
    Nat.le_add_right _ _
  exact (Nat.not_lt_of_ge
    ((Nat.mul_le_mul_left (e.prod e).size (Nat.succ_le_of_lt cardLt)).trans ha))
    (h.trans hb)

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
    {U : I → Type} [∀ i, DecidableEq (U i)] {e : ∀ i, Numbering (U i)}
    {R : ∀ i, U i → Finset (U i)} {p : ∀ i, U i × U i}

theorem SizeTime.meetTicks (n : SizeTime x e) : WordTime x (fun i => marks (meetTicks (e i))) :=
  WordTime.mul (n.prod n) (WordTime.add n (WordTime.fixed x (marks 1)))

theorem TestTime.meetTick
    (h : TestTime x (fun i => (e i).prod (e i)) (fun i p => p.2 ∈ R i p.1))
    (n : SizeTime x e) (hp : ValueTime x (fun i => (e i).prod (e i)) p) :
    WordTime x (fun i => marks (meetTick (e i) (R i) (p i))) :=
  WordTime.add (WordTime.mul (n.prod n) (h.interCard n (hp.fst n) (hp.snd n))) hp

#print axioms meetTick_injective
#print axioms meetTick_lt
#print axioms meetTick_order
#print axioms SizeTime.meetTicks
#print axioms TestTime.meetTick

end Andreev.Bit
