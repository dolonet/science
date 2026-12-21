import TestInjective
import FrameCoordinates
import CandidateCode
import FrameExists

namespace Andreev.Bit

open DG29.TraceControls

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {F : I → Type} [∀ i, Field (F i)] [∀ i, Fintype (F i)] [∀ i, Algebra Bit (F i)]
  {f : ∀ i, Numbering (F i)} {m : I → ℕ}

/-- Enumerate candidates in the supplied numbering, then invert the selected word table. -/
theorem FieldTime.chooseFrame (field : FieldTime x f)
    (card : ∀ i, Fintype.card (F i) = 2 ^ m i)
    (ms : WordTime x (fun i => marks (m i))) (num : Numbering Bit) :
    ∃ e : ∀ i, BitFrame (F i) (m i), ValueTime x f (fun i => (e i).alpha) ∧
      MatrixTime x f (fun i => Numbering.fin (m i)) (fun _ => num)
        (fun i v j => (e i).coord v j) := by
  classical
  have width : WordTime x (fun i => marks (2 ^ m i)) := by
    refine WordTime.congr field.size (fun _ => rfl) ?_
    intro i
    rw [(f i).size_card, card i]
  have test : TestTime x f (fun i a => FullWords a (m i)) := by
    refine TestTime.build _ field.size ?_
    intro J B _ w g a env arg
    have fs := field.pull g env
    have size : SizeTime w (fun j => Numbering.fin (2 ^ m (g j))) :=
      env.trans (width.reindex g)
    have words : MapTime w (fun j => Numbering.fin (2 ^ m (g j))) (fun j => f (g j))
        (fun j r => Andreev.Bit.rawWord (a j) (m (g j)) r.val) := by
      refine MapTime.build _ size fs.size ?_
      intro K C _ z r v sub idx
      have orig := sub.trans (env.reindex r)
      exact (fs.pull r sub).rawWord (arg.pull r sub) (orig.trans (ms.reindex (g ∘ r)))
        (orig.trans (width.reindex (g ∘ r))) idx
    exact words.isInjective size fs.size
  have ex (i : I) : ∃ a : F i, FullWords a (m i) := by
    obtain ⟨e⟩ := BitFrame.exists_frame _ (card i)
    exact ⟨_, e.fullWords⟩
  let a i := (f i).first _ (ex i)
  have compute : ValueTime x f a := test.first field.size ex
  have good (i : I) : FullWords (a i) (m i) := (f i).first_spec _ (ex i)
  choose e he using fun i => (good i).frame (card i)
  have hs : ValueTime x f (fun i => (e i).alpha) := by
    rw [show (fun i => (e i).alpha) = a from funext he]
    exact compute
  exact ⟨e, hs, field.frameBits card ms e hs num⟩

#print axioms Andreev.Bit.FieldTime.chooseFrame

end Andreev.Bit
