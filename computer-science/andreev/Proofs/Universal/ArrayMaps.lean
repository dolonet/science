import ReadArrayTime
import ArrayPackingTime
import PanelLocations

namespace Andreev.Bit

open DG29.TraceControls

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {F : I → Type} [∀ i, Field (F i)] [∀ i, Algebra Bit (F i)]
  {f : ∀ i, Numbering (F i)} {m s d : I → ℕ} {e : ∀ i, BitFrame (F i) (m i)}
  {num : Numbering Bit} {u : ∀ i, PanelCoord (d i) → Bit} {v : ∀ i, Fin (s i) → Bool}

/-- Compute the array in the inverse map even when the input is rejected. -/
theorem FrameTime.runArray (t : FrameTime x f num e) (l : LayoutTime x s d)
    (big : ∀ i, 2 * s i < 2 ^ d i)
    (input : TestTime x (fun i => Numbering.fin (s i)) (fun i j => v i j = true))
    (panel : MapTime x (fun i => panelCoordNumber (d i)) (fun _ => num) u) :
    MapTime x (fun i => pointNumber (s i) (d i)) f
      (fun i => (e i).packArray (v i) (runRecords (toPanel (u i)) (v i))) := by
  have access : PanelInputTime x s d (fun i => toPanel (u i)) v :=
    ⟨l,big,input,l.toPanel panel⟩
  exact t.packArray l input access.records

theorem FrameTime.uniqueArray [∀ i, CharP (F i) 2] [∀ i, DecidableEq (F i)]
    (t : FrameTime x f num e) (l : LayoutTime x s d)
    (big : ∀ i, 2 * s i < 2 ^ d i) (space : ∀ i, d i + 12 ≤ m i)
    (room : ∀ i, 32 * packSlots (d i) + 5 ≤ m i)
    (input : TestTime x (fun i => Numbering.fin (s i)) (fun i j => v i j = true))
    (panel : MapTime x (fun i => panelCoordNumber (d i)) (fun _ => num) u)
    {a : ∀ i, PackPoint (s i) (d i) → F i}
    (pass : ∀ i, (e i).ShiftPass (big i) (space i) (room i) (u i) (a i))
    (reads : ∀ i, dataBits (a i) = v i) :
    MapTime x (fun i => pointNumber (s i) (d i)) f a := by
  have eq : (fun i => (e i).packArray (v i) (runRecords (toPanel (u i)) (v i))) = a := by
    funext i
    rw [← reads i]
    exact (((e i).shift_pass (big i) (space i) (room i) (u i) (a i)).mp (pass i)).1
  rw [← eq]
  exact t.runArray l big input panel

#print axioms FrameTime.runArray
#print axioms FrameTime.uniqueArray

end Andreev.Bit
