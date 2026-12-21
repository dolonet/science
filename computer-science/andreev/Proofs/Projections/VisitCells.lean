import RouteCells

namespace Andreev.Direct

variable {F : Type} [Field F] {d M : ℕ}

theorem first_at (e : Fin (M+1) ↪ F) (p : Route d M) (v : Fin M → Fin M) (f : Place d → F)
    (start : rowAt f ⟨0,by omega⟩ = initialPacket e (cityWord p.path v)) (j : Fin M) :
    f (firstSite p j) = e (v j).succ := by
  have h := congrFun (congrFun start (p.path j)) false
  change f (firstSite p j) = e (cityWord p.path v (p.path j)) at h
  rw [city_at] at h
  exact h

theorem next_at (e : Fin (M+1) ↪ F) (p : Route d M) (v : Fin M → Fin M) (f : Place d → F)
    (start : rowAt f ⟨0,by omega⟩ = initialPacket e (cityWord p.path v)) (j : Fin M)
    (h : j.val+1 < M) :
    ((firstRead p (firstSite p j)).map f).sum = e (v ⟨j.val+1,h⟩).succ := by
  simp [firstRead,first_index,nextRead,h,first_at e p v f start]

theorem first_pass_at (e : Fin (M+1) ↪ F) (root : Fin M) (p : Route d M) (f : Place d → F)
    (pass : passFirst e root p f) (j : Fin M) :
    ∃ i : Fin M, f (firstSite p j) = e i.succ ∧ (j.val = 0 → i = root) := by
  have h := pass (firstSite p j) rfl
  rw [firstTest,first_index] at h
  exact h.1

#print axioms first_at
#print axioms next_at
#print axioms first_pass_at

end Andreev.Direct
