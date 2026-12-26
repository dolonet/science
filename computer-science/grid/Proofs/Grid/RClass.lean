import Grid.RClassRecognition
import Grid.RClassBudget

/-! The sign ranges stated in §7. The two orientations of the
one-sided case dispatch to the corresponding Horn engine. -/
namespace Grid.RClass
open Languages Recognize

theorem signed_inP (bridge : DecisionBridge) {p q : ℕ}
    (hmin : min p q = 1) (hmax : 2 ≤ max p q) (k : Target) :
    InP (TargetLanguage (RectReader.signsAtMost p q) k) := by
  by_cases hp : p ≤ q
  · rw [min_eq_left hp] at hmin
    rw [max_eq_right hp] at hmax
    subst p
    have hq : q = q-2+2 := by omega
    rw [hq]
    exact signs_dualHorn bridge (q-2) k
  · have hq : q ≤ p := Nat.le_of_not_ge hp
    rw [min_eq_right hq] at hmin
    rw [max_eq_left hq] at hmax
    subst q
    have hpp : p = p-2+2 := by omega
    rw [hpp]
    exact signs_horn bridge (p-2) k

theorem signed_inCoNP (bridge : WitnessBridge) {p q : ℕ} (h : 2 ≤ min p q) (k : Target) :
    InCoNP (TargetLanguage (RectReader.signsAtMost p q) k) := by
  have hp := h.trans (min_le_left p q)
  have hq := h.trans (min_le_right p q)
  have ep : p = p-2+2 := by omega
  have eq : q = q-2+2 := by omega
  rw [ep,eq]
  exact signs_counterexample bridge (p-2) (q-2) k

end Grid.RClass
