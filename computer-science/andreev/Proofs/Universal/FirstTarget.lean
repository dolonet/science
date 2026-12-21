import ReadingBits
import AppendValues
import PairSolve
import NetTime

namespace Andreev.Bit

open Andreev.Two DG29.TraceControls

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {F X Y D : I → Type} [∀ i, Field (F i)] [∀ i, Algebra Bit (F i)]
  {f : ∀ i, Numbering (F i)} {e : ∀ i, Numbering (X i)} {z : ∀ i, Numbering (Y i)}
  {m : I → ℕ} {a : ∀ i, F i ≃ₗ[Bit] (Fin (m i) → Bit)} {d : ∀ i, Numbering (D i)}

/-- The right-hand side for prescribed first readings and zero auxiliary and data readings. -/
theorem MapTime.firstTarget (xs : SizeTime x e) (ys : SizeTime x z) (ds : SizeTime x d)
    (fs : SizeTime x f) (ms : WordTime x (fun i => marks (m i))) (num : Numbering Bit)
    (bits : MatrixTime x f (fun i => Numbering.fin (m i)) (fun _ => num) (fun i v j => a i v j))
    {v : ∀ i, X i → F i} (hv : MapTime x e f v) :
    MapTime x (fun i => ((e i).prod (Numbering.fin (m i))).sum
      (((z i).prod (Numbering.fin (m i))).sum ((d i).prod (Numbering.fin (m i)))))
      (fun _ => num) (fun i => readingBits (X i) (Y i) (D i) (a i) (v i, 0, 0)) := by
  have coordSize := SizeTime.fin ms
  have firstRows := xs.prod coordSize
  have auxRows := ys.prod coordSize
  have dataRows := ds.prod coordSize
  have field : FieldTime x (fun _ => num) := FieldTime.fixedField num
  refine MapTime.joinRows firstRows (auxRows.sum dataRows) field.size
    (MapTime.build _ firstRows field.size ?_)
    (MapTime.joinRows auxRows dataRows field.size ?_ ?_)
  · intro J B _ y s r env hr
    have width := coordSize.pull s env
    have value := (hv.pull s env).apply (fs.pull s env) (hr.fst width)
    exact (bits.pull s env).apply width (field.size.pull s env) value (hr.snd width)
  · convert MapTime.zeroRows auxRows field using 1
    funext i r
    obtain ⟨_, k⟩ := r
    simp only [readingBits_aux, Pi.zero_apply, map_zero]
  · convert MapTime.zeroRows dataRows field using 1
    funext i r
    obtain ⟨_, k⟩ := r
    simp only [readingBits_data, Pi.zero_apply, map_zero]

#print axioms Andreev.Bit.MapTime.firstTarget

end Andreev.Bit
