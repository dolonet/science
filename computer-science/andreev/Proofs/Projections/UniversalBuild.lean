import UniversalInput
import FamilyTime

namespace Andreev.Bit

open Andreev.Network Andreev.Unroll DG285.Membership.FieldInput

variable (u : UniversalFamily)

theorem UniversalFamily.room (i : UniversalInput u.constant) :
    (48504000000 : ℝ) * (u.gates i.size : ℝ) * Real.logb 2 (Q i.f) ≤
      min (i.k : ℝ) (Real.sqrt (Q i.f)) := by
  have two : (2 : ℝ) ≤ (Q i.f : ℝ) := by exact_mod_cast i.order
  have pos : 0 < Real.logb 2 (Q i.f) :=
    Real.logb_pos (by norm_num) ((by norm_num : (1 : ℝ) < 2).trans_le two)
  have := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (family_bound u i.size)
      (by norm_num : (0 : ℝ) ≤ 48504000000)) pos.le
  refine this.trans (le_trans ?_ i.room)
  unfold UniversalFamily.constant
  push_cast
  exact le_of_eq (by ring)

def UniversalFamily.setup (i : UniversalInput u.constant) : SwitchInput :=
  ⟨programCount i.size,i.size.val,u.gates i.size,u.gates i.size,u.circuit i.size,
    i.size.property.trans (u.lower i.size),le_rfl,i.p,i.f,i.monic,i.k,u.room i,i.upper⟩

theorem UniversalFamily.setupTime :
    WordTime (@UniversalInput.word u.constant) (fun i => (u.setup i).word) := by
  let r (i : UniversalInput u.constant) := i.size
  have wd := WordTime.self (@UniversalInput.word u.constant)
  have s : WordTime (@UniversalInput.word u.constant) (fun i => sizeWord (r i)) := wd.left
  have c := s.trans (u.build.reindex r)
  have m := s.trans (u.gateCount.reindex r)
  have b := s.trans (programCount_time.reindex r)
  exact (c.pair (m.pair wd.right)).pair (b.pair s)

theorem UniversalFamily.shorter (i : UniversalInput u.constant) :
    i.word.length ≤ (u.setup i).word.length := by
  simp only [UniversalInput.word, SwitchInput.word, UniversalFamily.setup, SwitchInput.base,
    BuildInput.word, sizeWord, wordPair_length, marks_length]
  omega

theorem UniversalFamily.buildTime {w : Construction} (h : RepresentationTime id w) :
    OrderTime (fun i => Q i.f) (@UniversalInput.word u.constant)
      (fun i => (u.setup i).base.output (w (u.setup i).base)) :=
  (u.setupTime.trans (h.switchTable.reindex u.setup)).orderTime 21
    (fun i => (u.shorter i).trans (u.setup i).word_length)

#print axioms UniversalFamily.room
#print axioms UniversalFamily.setup
#print axioms UniversalFamily.setupTime
#print axioms UniversalFamily.shorter
#print axioms UniversalFamily.buildTime

end Andreev.Bit
