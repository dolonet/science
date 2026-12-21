import OpenMatrix

namespace Andreev.Bit

open DG285.Membership.FieldInput

variable (u : UniversalFamily) (w : Construction)

abbrev ChosenSetting :=
  (i : UniversalInput u.constant) × (Fin (programCount i.size) → Bool)

variable {u w}

def ChosenSetting.toSwitch (z : ChosenSetting u) : SwitchWord := ⟨u.setup z.1,z.2⟩

noncomputable def ChosenSetting.word (z : ChosenSetting u) :=
  wordPair z.1.word (List.ofFn z.2)

theorem ChosenSetting.length (z : ChosenSetting u) : z.word.length ≤ 22 * (Q z.1.f)^2 := by
  refine le_trans ?_ z.toSwitch.word_length
  simp only [ChosenSetting.word, ChosenSetting.toSwitch, SwitchWord.word, wordPair_length]
  exact Nat.add_le_add_right (u.shorter z.1) _

theorem UniversalFamily.openTime (u : UniversalFamily) (h : RepresentationTime id w) :
    OrderTime (fun z => Q z.1.f) (@ChosenSetting.word u)
      (fun z => SwitchWord.matrix w z.toSwitch) := by
  have wd := WordTime.self (@ChosenSetting.word u)
  have changeWord : WordTime (@ChosenSetting.word u) (fun z => z.toSwitch.word) :=
    (wd.left.trans (u.setupTime.reindex Sigma.fst)).pair wd.right
  exact (changeWord.trans (h.openMatrix.reindex ChosenSetting.toSwitch)).orderTime
    22 ChosenSetting.length

/-- The extra output is the entire matrix after selecting the program.
The original table and both maps use the same family and construction. -/
theorem universal_matrix : ∃ (v : UniversalFamily) (a : Construction),
    0 < v.constant ∧ UniversalOrder v a ∧
    OrderTime (fun z => Q z.1.f) (@ChosenSetting.word v)
      (fun z => SwitchWord.matrix a z.toSwitch) := by
  obtain ⟨v⟩ := universal_circuit
  obtain ⟨a,h,_,_⟩ := prescribed_time
  exact ⟨v,a,v.constant_pos,⟨v.buildTime h,ToProgram.order,v.forwardTime h,v.inverseTime h⟩,
    v.openTime h⟩

#print axioms ChosenSetting.length
#print axioms UniversalFamily.openTime
#print axioms universal_matrix

end Andreev.Bit
