import ForwardMatch
import AlternatingColor

namespace Andreev.Bit

variable {n : ℕ} (p : ForwardMatch n) (b : Bool)

/-- A source pair has at most one crossing request of each color. -/
theorem ForwardMatch.source_unique {i j u v : Fin n} (h : p.request b i j)
    (g : p.request b u v) (eq : i.val / 2 = u.val / 2) : (i, j) = (u, v) := by
  by_contra ne
  have hc : p.conflict false (i, j) (u, v) := ⟨h.1, g.1, ne, eq⟩
  exact pairColor_sound _ p.conflicts.color _ _ _ hc (h.2.trans g.2.symm)

/-- A target pair has at most one crossing request of each color. -/
theorem ForwardMatch.target_unique {i j u v : Fin n} (h : p.request b i j)
    (g : p.request b u v) (eq : j.val / 2 = v.val / 2) : (i, j) = (u, v) := by
  by_contra ne
  have hc : p.conflict true (i, j) (u, v) := ⟨h.1, g.1, ne, eq⟩
  exact pairColor_sound _ p.conflicts.color _ _ _ hc (h.2.trans g.2.symm)

/-- Contract consecutive pairs and keep the crossing requests of the chosen color
whose endpoints occur in the child. -/
noncomputable def ForwardMatch.child (m : ℕ) : ForwardMatch m where
  link a c := ∃ i j, p.request b i j ∧ i.val / 2 = a.val ∧ j.val / 2 = c.val
  forward a c := by
    rintro ⟨i, j, h, ha, hc⟩
    have hij := p.forward i j h.1.1
    have hcross := h.1.2
    change i.val < j.val at hij
    change i.val / 2 ≠ j.val / 2 at hcross
    change a.val < c.val
    omega
  outgoing a c d := by
    rintro ⟨i, j, h, hi, hj⟩ ⟨u, v, g, hu, hv⟩
    have e := congrArg Prod.snd (p.source_unique b h g (hi.trans hu.symm))
    exact Fin.ext (hj.symm.trans ((congrArg (fun x : Fin n => x.val / 2) e).trans hv))
  incoming a c d := by
    rintro ⟨i, j, h, hi, hj⟩ ⟨u, v, g, hu, hv⟩
    have e := congrArg Prod.fst (p.target_unique b h g (hj.trans hv.symm))
    exact Fin.ext (hi.symm.trans ((congrArg (fun x : Fin n => x.val / 2) e).trans hu))

theorem ForwardMatch.child_link {m : ℕ} {a c : Fin m} :
    (p.child b m).link a c ↔
      ∃ i j, p.request b i j ∧ i.val / 2 = a.val ∧ j.val / 2 = c.val :=
  Iff.rfl

#print axioms ForwardMatch.source_unique
#print axioms ForwardMatch.target_unique
#print axioms ForwardMatch.child
#print axioms ForwardMatch.child_link

end Andreev.Bit
