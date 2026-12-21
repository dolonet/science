import WiringLinks

namespace Andreev.Bit

private theorem parent_valid {d h v : ℕ} (above : h < d) (valid : v < 2^(d-h)) :
    v / 2 < 2^(d-(h+1)) := by
  have split : d-h = (d-(h+1))+1 := by omega
  rw [split, pow_succ] at valid
  omega

private theorem path_parent (v : ℕ) (b : Bool) : portPath v b / 2 = v := by
  cases b with
  | false => simp [portPath, Bool.toNat]
  | true =>
    simp [portPath, Bool.toNat]
    omega

private theorem path_bit (v : ℕ) (b : Bool) : decide (portPath v b % 2 = 1) = b := by
  cases b with
  | false => simp [portPath, Bool.toNat]
  | true =>
    simp [portPath, Bool.toNat]
    omega

private theorem path_recover (v : ℕ) : portPath (v / 2) (decide (v % 2 = 1)) = v := by
  by_cases bit : v % 2 = 1 <;> simp [portPath, Bool.toNat, bit] <;> omega

private theorem path_congr {n : ℕ} {α : Type} (f : (v : ℕ) → v < n → α)
    {v w : ℕ} (vt : v < n) (wt : w < n) (eq : v = w) : f v vt = f w wt := by
  subst w
  rfl

-- Each path is reached from its quotient by two, using the remainder as the child bit.
private def downSlice {d : ℕ} (P : PortNetwork) (T : Fin (portWidth d) → Bool)
    (h : ℕ) (ht : h ≤ d) (v : ℕ) (vt : v < 2^(d-h)) : Fin (portWidth h) → Bool :=
  if top : h = d then
    fun j => T (Fin.cast (congrArg portWidth top) j)
  else
    have above : h < d := by omega
    P.toChild h (v / 2) (downSlice P T (h+1) above (v / 2) (parent_valid above vt))
      (decide (v % 2 = 1))
termination_by d-h
decreasing_by simp_wf; omega

private theorem downSlice_child {d : ℕ} (P : PortNetwork) (T : Fin (portWidth d) → Bool)
    (h : ℕ) (ht : h+1 ≤ d) (v : ℕ) (vt : v < 2^(d-(h+1))) (b : Bool) :
    downSlice P T h (Nat.le_of_succ_le ht) (portPath v b) (portPath_valid ht vt b) =
      P.toChild h v (downSlice P T (h+1) ht v vt) b := by
  have notTop : h ≠ d := by omega
  rw [downSlice]
  simp only [dif_neg notTop, path_parent, path_bit]
  rw [path_congr (downSlice P T (h+1) ht) _ vt (path_parent v b)]

private theorem slice_eq_downSlice {d : ℕ} (P : PortNetwork) (T : Fin (portWidth d) → Bool)
    (S : Lane d → Bool) (links : DownLinks P S) (top : laneTop S = T)
    (h : ℕ) (ht : h ≤ d) (v : ℕ) (vt : v < 2^(d-h)) :
    laneSlice S ht vt = downSlice P T h ht v vt := by
  by_cases here : h = d
  · subst h
    have zero : v = 0 := by simpa using vt
    subst v
    rw [downSlice]
    simpa [laneSlice, laneTop, atLane, Lane.root] using top
  · have above : h < d := by omega
    have pv := parent_valid above vt
    have parent := slice_eq_downSlice P T S links top (h+1) above (v / 2) pv
    have child := links h above (v / 2) pv (decide (v % 2 = 1))
    rw [parent] at child
    rw [downSlice, dif_neg here]
    rw [path_congr (fun w valid => laneSlice S ht valid)
      (portPath_valid above pv _) vt (path_recover v)] at child
    exact child
termination_by d-h
decreasing_by simp_wf; omega

theorem down_unique {d : ℕ} (P : PortNetwork) (T : Fin (portWidth d) → Bool) :
    ∃! S : Lane d → Bool, DownLinks P S ∧ laneTop S = T := by
  let S : Lane d → Bool := fun a => downSlice P T a.h a.level a.v a.path a.index
  refine ⟨S, ⟨?_, ?_⟩, ?_⟩
  · intro h ht v vt b
    exact downSlice_child P T h ht v vt b
  · funext j
    change downSlice P T d le_rfl 0 (by simp) j = T j
    rw [downSlice]
    simp
  · intro other checks
    funext a
    cases a with
    | mk h v j ht vt jt =>
      exact congrFun (slice_eq_downSlice P T other checks.1 checks.2 h ht v vt) ⟨j, jt⟩

#print axioms Andreev.Bit.down_unique

end Andreev.Bit
