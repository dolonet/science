import ReadySignals
import RecordViewTime

namespace Andreev.Bit

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {s d k : I → ℕ} {p : ∀ i, Panel (d i)} {v : ∀ i, Fin (s i) → Bool}
  {S R : ∀ i, Lane (d i) → Bool}

theorem PanelInputTime.ready (t : PanelInputTime x s d p v)
    (wire : ∀ i, Wiring ((p i).program (s i)) (v i) (S i) (R i))
    (hs : TestTime x (fun i => laneNumber (d i)) (fun i a => priorS (k i) (S i) a = true))
    (hr : TestTime x (fun i => laneNumber (d i)) (fun i a => priorR (k i) (R i) a = true)) :
    ReadySignals x s d k p v S R := by
  have zt : RecordsTime x d (fun i => priorRecord (k i) (S i) (R i)) :=
    packSignals_time t.layout.depth t.layout.width hs hr
  refine ⟨t,wire,?_⟩
  intro J B _ w f a env arg
  exact (t.pull f env).atSite (zt.pull f env) arg

theorem priorS_done {d : ℕ} (S : Lane d → Bool) : priorS (lastSignal d + 1) S = S := by
  funext a
  exact if_pos (Nat.lt_succ_of_le (sourceKey_le_bound d a.h a.j a.level a.pos))

theorem priorR_done {d : ℕ} (R : Lane d → Bool) : priorR (lastSignal d + 1) R = R := by
  funext a
  exact if_pos (Nat.lt_succ_of_le (returnKey_le_bound d a.h a.j a.level a.pos))

#print axioms PanelInputTime.ready
#print axioms priorS_done
#print axioms priorR_done

end Andreev.Bit
