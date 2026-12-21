import JointInput
import TraceBits
import WordArith

namespace Andreev.Bit

open DG29.TraceControls

theorem joint_time {I : Type*} {A : Type} [Fintype A] {x : I → List A}
    {r n s : I → ℕ} {p : ∀ i, Fin (r i) → Bit} {v : ∀ i, Fin (n i) → Bool}
    {num : Numbering Bit}
    (rs : WordTime x (fun i => marks (r i))) (ns : WordTime x (fun i => marks (n i)))
    (ss : WordTime x (fun i => marks (s i))) (cut : ∀ i, r i + n i ≤ s i)
    (prog : MapTime x (fun i => Numbering.fin (r i)) (fun _ => num) p)
    (input : TestTime x (fun i => Numbering.fin (n i)) (fun i j => v i j = true)) :
    TestTime x (fun i => Numbering.fin (s i)) (fun i j => jointInput (s i) (p i) (v i) j = true) := by
  have pins : WordTime x (fun i => List.ofFn (readPins (p i))) :=
    (switchWord_time_iff (w := fun i => Numbering.fin (r i)) num rs).mpr prog
  have data : WordTime x (fun i => List.ofFn (v i)) := input.toBools
  have padding : WordTime x (fun i => List.replicate (s i - (r i + n i)) false) := by
    refine ((ss.sub (rs.add ns)).trans (WordTime.map _ (fun _ => false))).congr (fun _ => rfl) ?_
    intro i
    rw [marks, List.map_replicate]
  refine TestTime.ofBools (((pins.append data).append padding).congr (fun _ => rfl) ?_)
  intro i
  change _ = List.ofFn (jointInput (s i) (p i) (v i))
  have width : s i = r i + n i + (s i - (r i + n i)) :=
    (Nat.add_sub_of_le (cut i)).symm
  rw [List.ofFn_congr width, List.ofFn_add]
  have front : (fun j : Fin (r i + n i) =>
      jointInput (s i) (p i) (v i) (Fin.cast width.symm (Fin.castAdd _ j))) =
      Fin.append (readPins (p i)) (v i) := joint_prefix (cut i) (p i) (v i)
  have tail : (fun j : Fin (s i - (r i + n i)) =>
      jointInput (s i) (p i) (v i) (Fin.cast width.symm (Fin.natAdd _ j))) =
      fun _ => false := by
    funext j
    exact dif_neg (Nat.not_lt_of_le (Nat.le_add_right (r i + n i) j.val))
  rw [front, tail, List.ofFn_fin_append, List.ofFn_const]

end Andreev.Bit

#print axioms Andreev.Bit.joint_time
