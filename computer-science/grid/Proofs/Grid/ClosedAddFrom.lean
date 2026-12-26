import Grid.ClosedRegisterModel

/-! Addition and subtraction preserve their source by copying it into a
fixed scratch bank. Aliasing a destination and source is permitted. -/
namespace Grid.Closed.Register
open Code Macro

private theorem clear_after_copy (v : Values r) {i j : Fin r} (h : i ≠ j) (a b : ℕ) :
    Function.update (Function.update (Function.update v j a) i b) j 0 =
      Function.update (Function.update v i b) j 0 := by
  funext k
  by_cases hk : k = j
  · subst k; simp
  · by_cases hi : k = i
    · subst k; simp [h]
    · simp [hk,hi]

theorem addFrom_changes (input : Tape) (w : ℕ) (v : Values r) (hv : Fits v w) {i j k : Fin r}
    (hi : i ≠ k) (hj : j ≠ k) (hfit : v i+v j < 2^w) :
    Changes (addFrom i j k) input w v [] (Function.update (Function.update v i (v i+v j)) k 0) := by
  have hc := copy_changes input w v hj
  have he := addUsing_changes input w (Function.update v k (v j)) (updates_fit hv k _ (hv j)) hi
    (by simpa [hi] using hfit)
  simpa [hi,clear_after_copy v hi] using hc.seq he

theorem subFrom_changes (input : Tape) (w : ℕ) (v : Values r) (hv : Fits v w) {i j k : Fin r}
    (hi : i ≠ k) (hj : j ≠ k) :
    Changes (subFrom i j k) input w v [] (Function.update (Function.update v i (v i-v j)) k 0) := by
  have hc := copy_changes input w v hj
  have he := subUsing_changes input w (Function.update v k (v j)) (updates_fit hv k _ (hv j)) hi
  simpa [hi,clear_after_copy v hi] using hc.seq he

end Grid.Closed.Register
