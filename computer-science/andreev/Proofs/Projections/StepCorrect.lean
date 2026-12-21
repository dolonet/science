import GateTest
import StepValues

namespace Andreev.Direct

variable {F A : Type} [Field F] [LinearOrder A] {d : ℕ}

def nextPacket (e : A ↪ F) (hd : 0 < d) (t : ℕ) (x : Position d → A) : Packet d F :=
  fun i b =>
    let y := e (stepValues hd t x i)
    if b then
      if levelAt d t < groupAt d t ∧ i = lowSite hd t i then e (x i) + y else 0
    else y

private theorem funext_iff {α β : Type} (f g : α → β) : f = g ↔ ∀ i, f i = g i :=
  ⟨fun h i => congrFun h i, funext⟩

theorem step_correct [CharP F 2] (e : A ↪ F) (hd : 0 < d) (t : ℕ) (x : Position d → A)
    (p q : Packet d F) (old : ∀ i, p i false = e (x i)) :
    (∀ i b, stepPass e hd t p q i b) ↔ q = nextPacket e hd t x := by
  by_cases active : levelAt d t < groupAt d t
  · have at_pair (i : Position d) :
        let u := lowSite hd t i
        let v := highSite hd t i
        ((∀ c, stepPass e hd t p q u c) ∧ (∀ c, stepPass e hd t p q v c)) ↔
          q u = nextPacket e hd t x u ∧ q v = nextPacket e hd t x v := by
      obtain ⟨ne,_,lu,_,lv,_⟩ := clock_sites hd t i
      obtain ⟨low,high⟩ := step_values hd t x active i
      dsimp only
      refine (gate_test e hd t p q active i _ _ (old _) (old _)).trans ?_
      simp only [funext_iff, Bool.forall_bool, nextPacket, active, true_and, low, high, lu,
        lv, if_true, Bool.false_eq_true, if_false, ne.symm]
      exact ⟨fun ⟨a,b,c,h⟩ => ⟨⟨a,c.trans (by rw [a])⟩,b,h⟩,
        fun ⟨⟨a,c⟩,b,h⟩ => ⟨a,b,c.trans (by rw [a]),h⟩⟩
    constructor
    · intro passes
      funext i
      have pair := (at_pair i).mp ⟨passes _, passes _⟩
      rcases (clock_sites hd t i).2.1 with h | h
      · exact congrArg q h |>.trans (pair.1.trans (congrArg _ h.symm))
      · exact congrArg q h |>.trans (pair.2.trans (congrArg _ h.symm))
    · rintro rfl i
      have pair := (at_pair i).mpr ⟨rfl,rfl⟩
      rcases (clock_sites hd t i).2.1 with h | h
      · exact h.symm ▸ pair.1
      · exact h.symm ▸ pair.2
  · simp only [copy_pass e hd t p q active, funext_iff, Bool.forall_bool, nextPacket,
      stepValues, active, false_and, if_false, Bool.false_eq_true, if_true, old]

#print axioms step_correct

end Andreev.Direct
