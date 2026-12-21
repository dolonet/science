import MarkedIso

namespace Andreev.Marked

variable {r : ℕ} {hr : 0 < r} {σ σ' τ : Equiv.Perm (Fin r)}

/-- Incidence keeps edge IDs, including those of parallel edges. -/
def Incident (hr : 0 < r) (τ : Equiv.Perm (Fin r)) (v : Nodes r) :=
  {e : Bonds r // (cycleGraph hr τ).src e = v ∨ (cycleGraph hr τ).dst e = v}

private def matchingAt (τ : Equiv.Perm (Fin r)) (v : Nodes r) : Fin r :=
  if h : v.val < r then ⟨v.val, h⟩ else τ.symm ⟨v.val - r, by omega⟩

@[simp] private theorem matchingAt_lo (i : Fin r) :
    matchingAt τ (lo i) = i := by
  simp [matchingAt, i.isLt]

@[simp] private theorem matchingAt_hi (i : Fin r) :
    matchingAt τ (hi i) = τ.symm i := by
  simp [matchingAt]

private theorem matchingAt_incident (v : Nodes r) :
    (cycleGraph hr τ).src (.inr (matchingAt τ v)) = v ∨
      (cycleGraph hr τ).dst (.inr (matchingAt τ v)) = v := by
  rcases lo_or_hi v with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · exact Or.inl (by simp)
  · exact Or.inr (by simp)

private theorem cycle_ports_ne (v : Nodes r) : v ≠ (finRotate (2 * r)).symm v := by
  intro h
  have hv : finRotate (2 * r) v = v :=
    (congrArg (finRotate (2 * r)) h).trans ((finRotate (2 * r)).apply_symm_apply v)
  exact (cycleGraph hr τ).loopless (.inl v) hv.symm

private def portEdge (hr : 0 < r) (τ : Equiv.Perm (Fin r)) (v : Nodes r)
    (p : Fin 3) : Incident hr τ v :=
  if p = 0 then ⟨.inl v, Or.inl rfl⟩
  else if p = 1 then ⟨.inl ((finRotate (2 * r)).symm v), Or.inr (by simp)⟩
  else ⟨.inr (matchingAt τ v), matchingAt_incident v⟩

private def edgePort (v : Nodes r) (e : Bonds r) : Fin 3 :=
  if e = .inl v then 0 else if e = .inl ((finRotate (2 * r)).symm v) then 1 else 2

/-- Ports 0 and 1 are the forward and backward cycle edges. Port 2 is the matching. -/
def ports (hr : 0 < r) (τ : Equiv.Perm (Fin r)) (v : Nodes r) :
    Fin 3 ≃ Incident hr τ v where
  toFun := portEdge hr τ v
  invFun e := edgePort v e.val
  left_inv p := by
    have hne := cycle_ports_ne (hr := hr) (τ := τ) v
    fin_cases p <;> simp [portEdge, edgePort, Ne.symm hne]
  right_inv e := by
    obtain ⟨e, he⟩ := e
    apply Subtype.ext
    cases e with
    | inl i =>
      rcases he with h | h
      · change i = v at h
        subst v
        simp [edgePort, portEdge]
      · change finRotate (2 * r) i = v at h
        subst v
        have hne := cycle_ports_ne (hr := hr) (τ := τ) (finRotate (2 * r) i)
        simp only [Equiv.symm_apply_apply] at hne
        simp [edgePort, portEdge, Ne.symm hne]
    | inr i =>
      rcases he with h | h
      · change lo i = v at h
        subst v
        simp [edgePort, portEdge]
      · change hi (τ i) = v at h
        subst v
        simp [edgePort, portEdge]

private def cycleIncidence (f : Renaming hr σ τ) (v : Nodes r) : Incident hr τ v :=
  ⟨f.bond (.inl (f.node.symm v)), by
    have h := f.ends (.inl (f.node.symm v))
    simp only [cycleGraph_src_inl, Equiv.apply_symm_apply] at h
    exact h.elim (fun h => Or.inl h.1.symm) (fun h => Or.inr h.1.symm)⟩

/-- Record the image of vertex zero and the outgoing cycle edge at each image vertex. -/
def cycleCode (f : Renaming hr σ τ) : Nodes r × (Nodes r → Fin 3) :=
  (f.node ⟨0, by omega⟩, fun v => (ports hr τ v).symm (cycleIncidence f v))

private theorem cycleCode_port (f : Renaming hr σ τ) (i : Nodes r) :
    ((ports hr τ (f.node i)) ((cycleCode f).2 (f.node i))).val = f.bond (.inl i) := by
  simp [cycleCode, cycleIncidence]

private theorem next_image_eq (f : Renaming hr σ τ) (g : Renaming hr σ' τ)
    (i : Nodes r) (hv : f.node i = g.node i) (he : f.bond (.inl i) = g.bond (.inl i)) :
    f.node (finRotate (2 * r) i) = g.node (finRotate (2 * r) i) := by
  have hf := f.ends (.inl i)
  have hg := g.ends (.inl i)
  simp only [cycleGraph_src_inl, cycleGraph_dst_inl] at hf hg
  rw [← he, ← hv] at hg
  have hl := (cycleGraph hr τ).loopless (f.bond (.inl i))
  rcases hf with ⟨hfs, hfd⟩ | ⟨hfs, hfd⟩
  · rcases hg with ⟨_, hgd⟩ | ⟨hgs, _⟩
    · exact hfd.trans hgd.symm
    · exact (hl (hfs.symm.trans hgs)).elim
  · rcases hg with ⟨hgs, _⟩ | ⟨_, hgd⟩
    · exact (hl (hgs.symm.trans hfs)).elim
    · exact hfd.trans hgd.symm

theorem cycleCode_inj (f : Renaming hr σ τ) (g : Renaming hr σ' τ)
    (h : cycleCode f = cycleCode g) :
    f.node = g.node ∧ ∀ i, f.bond (.inl i) = g.bond (.inl i) := by
  have bond_eq (i : Nodes r) (hv : f.node i = g.node i) :
      f.bond (.inl i) = g.bond (.inl i) := by
    rw [← cycleCode_port f i, ← cycleCode_port g i, h, hv]
  have node_eq (k : ℕ) (hk : k < 2 * r) : f.node ⟨k, hk⟩ = g.node ⟨k, hk⟩ := by
    induction k with
    | zero => exact congrArg Prod.fst h
    | succ k ih =>
      have hk' : k < 2 * r := by omega
      have hv := ih hk'
      have hn := next_image_eq f g ⟨k, hk'⟩ hv (bond_eq ⟨k, hk'⟩ hv)
      simpa only [finRotate_step ⟨k, hk'⟩ hk] using hn
  exact ⟨Equiv.ext (fun i => node_eq i.val i.isLt), fun i => bond_eq i (node_eq i.val i.isLt)⟩

end Andreev.Marked

#print axioms Andreev.Marked.ports
#print axioms Andreev.Marked.cycleCode
#print axioms Andreev.Marked.cycleCode_inj
