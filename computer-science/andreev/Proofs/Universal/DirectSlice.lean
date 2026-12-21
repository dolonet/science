import JointInput
import CompileCorrect
import PanelCorrect
import CompactField

namespace Andreev.Bit

open DG29.TraceControls Andreev.Network

variable {r n s d g : ℕ}

noncomputable def fixedPanel (d : ℕ) (C : RawCircuit (r+n) g) (hg : g ≤ s) :
    Compact.Tap s d → Bit :=
  fun j => if big : 2*s < 2^d then scalarBit (Compact.compile d C hg big j) else 0

theorem fixedPanel_of_big (big : 2*s < 2^d) (C : RawCircuit (r+n) g) (hg : g ≤ s) :
    fixedPanel d C hg = fun j => scalarBit (Compact.compile d C hg big j) :=
  funext fun _ => dif_pos big

theorem fixedPanel_controls (big : 2*s < 2^d) (C : RawCircuit (r+n) g) (hg : g ≤ s) :
    Compact.controls (fixedPanel d C hg) = Compact.panel (Compact.compile d C hg big) := by
  rw [fixedPanel_of_big big C hg]
  unfold Compact.controls
  apply congrArg (Compact.panel : Compact.Program s d → Panel d)
  funext j
  exact scalarBit.symm_apply_apply _

theorem direct_slice (big : 2*s < 2^d) (C : RawCircuit (r+n) g) (hg : g ≤ s)
    (cut : r+n ≤ s) (p : Fin r → Bit) :
    ∃ h : {z // ((Compact.controls (fixedPanel d C hg)).program s).accepts big z ∧
          MatchesPins (fun i => i.val < r) (pinWord s p) z} ≃
        {x // C.accepted (Fin.append (readPins p) x)},
      (∀ z j, (h z).val j = z.val (rightSlot cut j)) ∧
      (∀ x, (h.symm x).val = jointInput s p x.val) := by
  let ok := fun z => ((Compact.controls (fixedPanel d C hg)).program s).accepts big z ∧
    MatchesPins (fun i => i.val < r) (pinWord s p) z
  have spec (z : Fin s → Bool) : ok z ↔
      (C.accepted (fun j => z (Fin.castLE cut j)) ∧ ∀ i, r+n ≤ i.val → z i = false) ∧
        MatchesPins (fun i => i.val < r) (pinWord s p) z := by
    simp only [ok, fixedPanel_controls big C hg]
    exact and_congr (Compact.compiler C hg cut big z) Iff.rfl
  let take := fun z : Fin s → Bool => fun j => z (rightSlot cut j)
  have unique (z : {z // ok z}) : jointInput s p (take z.val) = z.val :=
    joint_unique cut p z.val z.property.2 ((spec z.val).mp z.property).1.2
  have accept (z : {z // ok z}) : C.accepted (Fin.append (readPins p) (take z.val)) := by
    rw [← joint_prefix cut, unique z]
    exact ((spec z.val).mp z.property).1.1
  let h : {z // ok z} ≃ {x // C.accepted (Fin.append (readPins p) x)} :=
    { toFun := fun z => ⟨take z.val,accept z⟩
      invFun := fun x => ⟨jointInput s p x.val, (spec _).mpr
        ⟨⟨by rw [joint_prefix]; exact x.property, fun _ hj => dif_neg (not_lt.mpr hj)⟩,
          joint_pins p x.val⟩⟩
      left_inv := fun z => Subtype.ext (unique z)
      right_inv := fun x => Subtype.ext (funext (joint_right cut p x.val)) }
  exact ⟨h,fun _ _ => rfl,fun _ => rfl⟩

#print axioms fixedPanel
#print axioms fixedPanel_of_big
#print axioms fixedPanel_controls
#print axioms direct_slice

end Andreev.Bit
