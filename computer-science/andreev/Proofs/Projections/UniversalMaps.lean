import UniversalBuild

namespace Andreev.Bit

open Andreev.Network Andreev.Projection DG285.Membership.FieldInput

variable (u : UniversalFamily) (w : Construction)

abbrev UniversalAccept :=
  (i : UniversalInput u.constant) × (σ : Fin (programCount i.size) → Bool) ×
    {x : Fin i.size.val → Bool // (u.circuit i.size).accepted (Fin.append σ x)}

abbrev UniversalFit :=
  (i : UniversalInput u.constant) × (σ : Fin (programCount i.size) → Bool) ×
    {P : BoundedPolynomial (AdjoinRoot i.f) i.k //
      ∀ a, ((w (u.setup i).base).programmed σ).matrix a (P.val.eval a) = true}

variable {u w}

def UniversalAccept.toSwitch (z : UniversalAccept u) : SwitchAccept :=
  ⟨u.setup z.1,z.2.1,z.2.2⟩

def UniversalFit.toSwitch (z : UniversalFit u w) : SwitchFit w :=
  ⟨u.setup z.1,z.2.1,z.2.2⟩

noncomputable def UniversalAccept.word (z : UniversalAccept u) :=
  wordPair z.1.word (wordPair (List.ofFn z.2.1) (List.ofFn z.2.2.val))

noncomputable def UniversalFit.word (z : UniversalFit u w) :=
  wordPair z.1.word (wordPair (List.ofFn z.2.1)
    (bitTape (index z.1.f z.1.monic) z.2.2.val))

theorem UniversalAccept.length (z : UniversalAccept u) : z.word.length ≤ 22 * (Q z.1.f)^2 := by
  refine le_trans ?_ z.toSwitch.word_length
  simp only [UniversalAccept.word, UniversalAccept.toSwitch, SwitchAccept.word, wordPair_length]
  exact Nat.add_le_add_right (u.shorter z.1) _

theorem UniversalFit.length (z : UniversalFit u w) : z.word.length ≤ 23 * (Q z.1.f)^2 := by
  refine le_trans ?_ z.toSwitch.word_length
  simp only [UniversalFit.word, UniversalFit.toSwitch, SwitchFit.word, wordPair_length]
  exact Nat.add_le_add_right (u.shorter z.1) _

theorem UniversalFamily.forwardTime (u : UniversalFamily) (h : RepresentationTime id w) :
    OrderTime (fun z => Q z.1.f) (@UniversalAccept.word u)
      (fun z => bitTape (index z.1.f z.1.monic)
        (forwardPoly ((w (u.setup z.1).base).programmed z.2.1) z.2.2)) := by
  have wd := WordTime.self (@UniversalAccept.word u)
  have changeWord : WordTime (@UniversalAccept.word u)
      (fun z => z.toSwitch.word) :=
    (wd.left.trans (u.setupTime.reindex Sigma.fst)).pair wd.right
  exact (changeWord.trans (h.switchForward.reindex UniversalAccept.toSwitch)).orderTime
    22 UniversalAccept.length

theorem UniversalFamily.inverseTime (u : UniversalFamily) (h : RepresentationTime id w) :
    OrderTime (fun z => Q z.1.f) (@UniversalFit.word u w)
      (fun z => List.ofFn (((w (u.setup z.1).base).programmed z.2.1).equiv z.2.2).val) := by
  have wd := WordTime.self (@UniversalFit.word u w)
  have changeWord : WordTime (@UniversalFit.word u w)
      (fun z => z.toSwitch.word) :=
    (wd.left.trans (u.setupTime.reindex Sigma.fst)).pair wd.right
  exact (changeWord.trans (h.switchInverse.reindex UniversalFit.toSwitch)).orderTime
    23 UniversalFit.length

#print axioms UniversalAccept.length
#print axioms UniversalFit.length
#print axioms UniversalFamily.forwardTime
#print axioms UniversalFamily.inverseTime

end Andreev.Bit
