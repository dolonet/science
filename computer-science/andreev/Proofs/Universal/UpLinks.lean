import WiringLinks

namespace Andreev.Bit

/-- At every height and valid path, the local returns agree with routing from
the source slice at that path. -/
theorem UpLinks.slice {d : ℕ} {P : PortNetwork} {S R : Lane d → Bool}
    (hr : UpLinks P S R) (hs : DownLinks P S)
    (h : ℕ) (ht : h ≤ d) (v : ℕ) (vt : v < 2^(d-h)) :
    laneSlice R ht vt = P.route h v (laneSlice S ht vt) := by
  induction h generalizing v with
  | zero =>
    funext j
    rw [PortNetwork.route]
    exact hr.leaf v vt j
  | succ h ih =>
    funext j
    rw [hr.node h ht v vt j, PortNetwork.route]
    simp only [ih _ _ (portPath_valid ht vt _), hs h ht v vt]

theorem up_unique {d : ℕ} (P : PortNetwork) (S : Lane d → Bool)
    (hs : DownLinks P S) : ∃! R : Lane d → Bool, UpLinks P S R := by
  let R : Lane d → Bool := fun a =>
    P.route a.h a.v (laneSlice S a.level a.path) a.index
  have slice (h : ℕ) (ht : h ≤ d) (v : ℕ) (vt : v < 2^(d-h)) :
      laneSlice R ht vt = P.route h v (laneSlice S ht vt) := rfl
  refine ⟨R, ⟨?_, ?_⟩, ?_⟩
  · intro v vt j
    rw [slice, PortNetwork.route]
  · intro h ht v vt j
    rw [slice, PortNetwork.route]
    simp only [slice _ _ _ (portPath_valid ht vt _), hs h ht v vt]
  · intro Q hQ
    funext a
    cases a with
    | mk h v j ht vt jt =>
      exact congrFun (hQ.slice hs h ht v vt) ⟨j, jt⟩

theorem UpLinks.top {d : ℕ} {P : PortNetwork} {S R : Lane d → Bool}
    (hr : UpLinks P S R) (hs : DownLinks P S) :
    laneTop R = P.route d 0 (laneTop S) :=
  hr.slice hs d le_rfl 0 (by simp)

#print axioms Andreev.Bit.UpLinks.slice
#print axioms Andreev.Bit.up_unique
#print axioms Andreev.Bit.UpLinks.top

end Andreev.Bit
