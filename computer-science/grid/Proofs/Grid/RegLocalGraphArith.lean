import Grid.RegLocalArith
import Grid.RegLocalGraphWrite

/-! Graph arithmetic has the same readable digit state as the shared
ripple pass. The conversion below identifies the graph's numeric
registers with the corresponding bit registers of the local frames. -/
namespace Grid.RegLocal.Graph
open Grid.LogGraph.Run Grid.CircuitTape

def digitsWord {w : ℕ} (a : Grid.LogGraph.Run.Word w) : Grid.CircuitRun.Word w :=
  ⟨a.digits,a.digits_length⟩

@[simp] theorem digitsWord_value {w : ℕ} (a : Grid.LogGraph.Run.Word w) : (digitsWord a).value = a.val :=
  a.digits_value

theorem digitsWord_eq {w : ℕ} (a : Grid.LogGraph.Run.Word w) : digitsWord a = Grid.CircuitRun.Word.ofNat w a.val :=
  Grid.CircuitRun.word_injective (by rw [digitsWord_value,Grid.CircuitRun.Word.ofNat_value a.isLt])

theorem graph_ripple {w : ℕ} (a b : Grid.LogGraph.Run.Word w) (c : Bool) (u : Grid.CircuitRun.RippleState)
    (h : Grid.CircuitRun.RippleReached (Grid.CircuitRun.rippleStart (digitsWord a) (digitsWord b) c) u) :
    u.output = rippleIn (w := w) a.digits b.digits [] (by simp) (by simp) c ∧
      u.left.length+u.right.length+u.written.length+1 ≤ 2*w+1 := by
  refine ⟨?_,(Grid.CircuitRun.ripple_live (digitsWord a) (digitsWord b) c u h).2.2.1⟩
  rw [rippleIn_value]
  induction h with
  | first => rfl
  | next _ h ih => exact (Grid.CircuitRun.RippleState.step_output h).symm.trans ih

theorem graph_product {w : ℕ} (a s : Grid.LogGraph.Run.Word w) (j : ℕ)
    (h : s.val+a.val*j < 2^w) (hj : j < 2^w) :
    (ProductFrame.result ⟨digitsWord a,j,digitsWord s⟩) = some (digitsWord (addTimes a j s h hj)) := by
  have H := Grid.CircuitRun.Word.mulLoop_spec (digitsWord a) (digitsWord s) j (by
    simpa only [digitsWord_value] using h)
  change (digitsWord a).mulLoop j (digitsWord s) = _
  rw [H,digitsWord_eq (addTimes a j s h hj),addTimes_value]
  simp only [digitsWord_value]

theorem graph_division {w : ℕ} (hw : 0 < w) (d q r : Grid.LogGraph.Run.Word w) (j : ℕ)
    (hd : 0 < d.val) (h : q.val*d.val+r.val < 2^w) (hj : j < 2^w) :
    let a := takeAway hw d hd j q r h hj
    (DivisionFrame.result ⟨digitsWord d,j,digitsWord q,digitsWord r⟩) =
      some (digitsWord a.1,digitsWord a.2) := by
  dsimp only [DivisionFrame.result]
  have H := Grid.CircuitRun.Word.divLoop_spec (digitsWord d) (digitsWord r) (digitsWord q) j
    (by simpa only [digitsWord_value] using hd) (by simpa only [digitsWord_value] using h)
  have he := takeAway_value hw d hd j q r h hj
  rw [digitsWord_eq (takeAway hw d hd j q r h hj).1,digitsWord_eq (takeAway hw d hd j q r h hj).2]
  have h₁ := congrArg Prod.fst he
  have h₂ := congrArg Prod.snd he
  dsimp only at h₁ h₂
  rw [h₁,h₂]
  simpa only [digitsWord_value] using H

theorem graph_power {w : ℕ} (a s : Grid.LogGraph.Run.Word w) (j : ℕ) (ha : 0 < a.val)
    (h : s.val*a.val^j < 2^w) (hj : j < 2^w) :
    (digitsWord a).powLoop j (digitsWord s) = some (digitsWord (power a j s h hj)) := by
  have H := Grid.CircuitRun.Word.powLoop_exact (digitsWord a) (digitsWord s) j
    (by simpa only [digitsWord_value] using ha)
    (by simpa only [digitsWord_value] using h)
  rw [H,digitsWord_eq (power a j s h hj),power_value]
  simp only [digitsWord_value]

end Grid.RegLocal.Graph
