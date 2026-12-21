import NetRules

namespace Andreev.Bit

variable {s d : ℕ}

private theorem rootBlock_lt (j : Fin (portWidth d)) : j.val / 4 < 2 ^ d := by
  have hj := j.isLt
  unfold portWidth at hj
  omega

/-- The gate's two return ports followed by its four truth-table entries. -/
def netRootOpWire (j : Fin (portWidth d)) (h : j.val % 4 = 2) (a : Fin 6) : NetWire s d :=
  if ha : a.val < 2 then
    retWire (Lane.root ⟨4 * (j.val / 4) + a.val, by omega⟩)
  else
    cfgWire (.inr (.inr (.inl
      (⟨j.val / 4, rootBlock_lt j⟩, decide (4 ≤ a.val), decide (a.val % 2 = 1)))))

/-- Wires for one root source. Unused ports are connected to false. -/
def netRootWire (s : ℕ) {d : ℕ} (j : Fin (portWidth d)) (a : Fin 6) : NetWire s d :=
  if h : j.val / 4 < s then
    if j.val % 4 = 0 ∧ a.val = 0 then datumWire ⟨j.val / 4, h⟩ else offWire
  else if j.val % 4 < 2 then
    if a.val = 0 then retWire (Lane.root j) else offWire
  else if h : j.val % 4 = 2 then
    netRootOpWire j h a
  else offWire

private def rootOpIndex (a b : Bool) : Fin 6 :=
  if a then (if b then 5 else 4) else (if b then 3 else 2)

def netRootTable (s : ℕ) {d : ℕ} (j : Fin (portWidth d)) (b : Fin 6 → Bool) : Bool :=
  if s ≤ j.val / 4 ∧ j.val % 4 = 2 then b (rootOpIndex (b 0) (b 1)) else b 0

private theorem rootReturn_before {j i : Fin (portWidth d)} (h : i.val ≤ j.val) :
    netKey s d (.inl (Lane.root i)) < sourceKey d d j.val := by
  change returnKey d d i.val < sourceKey d d j.val
  refine (returnKey_lt_sourceKey d d i.val (Nat.le_refl d)).trans_le ?_
  simp only [sourceKey, Nat.sub_self, pow_zero, Nat.one_mul, Nat.add_zero]
  exact Nat.mul_le_mul_right _ (Nat.add_le_add_right h 1)

private theorem netRootOpWire_earlier {j : Fin (portWidth d)} (h : j.val % 4 = 2)
    {a : Fin 6} {w : NetVertex s d} (hw : netRootOpWire j h a = .inr (.inr w)) :
    netKey s d w < sourceKey d d j.val := by
  unfold netRootOpWire at hw
  split at hw
  · cases hw
    exact rootReturn_before (show 4 * (j.val / 4) + a.val ≤ j.val by omega)
  · cases hw

private theorem netRootWire_earlier (j : Fin (portWidth d)) (a : Fin 6) (w : NetVertex s d)
    (hw : netRootWire s j a = .inr (.inr w)) : netKey s d w < sourceKey d d j.val := by
  unfold netRootWire at hw
  split at hw
  · split at hw <;> cases hw
  · split at hw
    · split at hw
      · cases hw
        exact rootReturn_before (Nat.le_refl _)
      · cases hw
    · split at hw
      · exact netRootOpWire_earlier (by assumption) hw
      · cases hw

def netRoot (s : ℕ) {d : ℕ} (j : Fin (portWidth d)) : NetRule s d (sourceKey d d j.val) where
  wire := netRootWire s j
  table := netRootTable s j
  earlier := netRootWire_earlier j

private theorem netRootOpWire_lookup (σ : Setting s d) (x : Fin s → Bool)
    (z : NetVertex s d → Bool) (j : Fin (portWidth d)) (h : j.val % 4 = 2) (a b : Bool) :
    planValue (Fin.append σ x) z (netRootOpWire j h (rootOpIndex a b)) =
      (decodeProgram σ).op (j.val / 4) a b := by
  simp only [decodeProgram, dif_pos (rootBlock_lt j)]
  cases a <;> cases b <;> exact cfgWire_val σ x z _

theorem netRoot_run {s d} (σ : Setting s d) (x : Fin s → Bool)
    (z : NetVertex s d → Bool) (j : Fin (portWidth d)) :
    (netRoot s j).run (Fin.append σ x) z =
      rootSource x (decodeProgram σ).op (fun i => netR z (Lane.root i)) j := by
  unfold BitRule.run netRoot netRootTable rootSource
  by_cases hd : j.val / 4 < s
  · have hn : ¬ (s ≤ j.val / 4 ∧ j.val % 4 = 2) := fun h => (Nat.not_le_of_lt hd) h.1
    by_cases h0 : j.val % 4 = 0
    · simp [hn, netRootWire, hd, h0]
    · simp [hn, netRootWire, hd, h0, offWire, planValue]
  · by_cases ha : j.val % 4 < 2
    · have hn : ¬ (s ≤ j.val / 4 ∧ j.val % 4 = 2) := by omega
      simp [hn, netRootWire, hd, ha, retWire, netR, planValue]
    · by_cases ho : j.val % 4 = 2
      · have hg : s ≤ j.val / 4 ∧ j.val % 4 = 2 := ⟨Nat.le_of_not_gt hd, ho⟩
        simp only [if_pos hg, netRootWire, dif_neg hd, if_neg ha, dif_pos ho]
        rw [netRootOpWire_lookup]
        rfl
      · have hn : ¬ (s ≤ j.val / 4 ∧ j.val % 4 = 2) := fun h => ho h.2
        simp [hn, netRootWire, hd, ha, ho, offWire, planValue]

#print axioms netRootOpWire
#print axioms netRootWire
#print axioms netRootTable
#print axioms netRoot
#print axioms netRoot_run

end Andreev.Bit
