import ArrayPass
import CompileCorrect
import FixedSetting
import PanelBudget
import PanelCorrect

namespace Andreev.Bit

open DG29.TraceControls Andreev.Two Andreev.Network

def panelAccepts {s d : ℕ} (big : 2*s < 2^d)
    {B : Type} (shift : (B → Bit) ≃ₗ[Bit] (PanelCoord d → Bit))
    (u : B → Bit) (x : Fin s → Bool) : Prop :=
  ((toPanel (shift u)).program s).accepts big x

theorem panel_fixed_setting_linear :
    ∃ K : ℕ, ∀ {s d : ℕ}, 2 ≤ s → ∀ big : 2*s < 2^d, 2^d ≤ 6*s →
      ∀ {B : Type} (shift : (B → Bit) ≃ₗ[Bit] (PanelCoord d → Bit)) (u : B → Bit),
        ∃ m ≤ K*s, ∃ C : RawCircuit s m, ∀ x, C.accepted x ↔ panelAccepts big shift u x := by
  obtain ⟨K, hK⟩ := fixed_setting_linear
  refine ⟨K, ?_⟩
  intro s d hs big small B shift u
  exact hK hs big small ((toPanel (shift u)).program s)

theorem panel_compile_correct {s d n m : ℕ} {B : Type}
    (shift : (B → Bit) ≃ₗ[Bit] (PanelCoord d → Bit))
    (C : RawCircuit n m) (hm : m ≤ s) (hn : n ≤ s)
    (big : 2*s < 2^d) (x : Fin s → Bool) :
    panelAccepts big shift (shift.symm (fromPanel (writePanel (compileBits d C hm)))) x ↔
      C.accepted (fun a => x (Fin.castLE hn a)) ∧ ∀ a : Fin s, n ≤ a.val → x a = false := by
  rw [panelAccepts, shift.apply_symm_apply, toPanel_fromPanel, writePanel_correct,
    compileBits_correct C hm hn]

theorem panel_switch_bounds {s : ℕ} (hs : 2 ≤ s) {B : Type}
    (hcard : Nat.card B = Fintype.card (PanelCoord (networkDepth s))) :
    s * (Nat.log 2 s + 1) ≤ Nat.card B ∧
      Nat.card B ≤ 10240 * (s * (Nat.log 2 s + 1)) := by
  rw [hcard, card_packSite_panelBit]
  exact ⟨switchCount_lower hs, switchCount_upper hs⟩

end Andreev.Bit

#print axioms Andreev.Bit.panel_fixed_setting_linear
#print axioms Andreev.Bit.panel_compile_correct
#print axioms Andreev.Bit.panel_switch_bounds
