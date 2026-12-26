import Grid.ClosedUnwritten
import Grid.ClosedGraphDecode

/-! Arithmetic and decoders only write their destinations and the
explicitly allocated scratch slots. Read-only digit data is preserved. -/
namespace Grid.Closed
open Code
namespace Macro

@[simp] theorem rewind_writes (i : Fin r) (h : Head r) : (rewind h).writes i = false := rfl
@[simp] theorem move_writes (i : Fin r) (h : Head r) (d : Side) : (move h d).writes i = false := rfl
@[simp] theorem put_writes (i j : Fin r) (b : Bool) : (put j b).writes i = decide (i = j) := rfl
@[simp] theorem carry_writes (i j : Fin r) : (carry j).writes i = decide (i = j) := by simp [carry,Code.writes,Atom.writes]
@[simp] theorem erase_writes (i j : Fin r) : (erase j).writes i = decide (i = j) := by simp [erase,Code.writes,Atom.writes]
@[simp] theorem installBits_writes (i j : Fin r) (b : List Bool) (h : i ≠ j) :
    (installBits j b).writes i = false := by induction b <;> simp [installBits,Code.writes,Atom.writes,h, *]
@[simp] theorem install_writes (i j : Fin r) (n : ℕ) (h : i ≠ j) :
    (install j n).writes i = false := by simp [install,Code.writes,Atom.writes,h]
@[simp] theorem copy_writes (i j : Fin r) (h : Head r) : (copy h j).writes i = decide (i = j) := by
  simp [copy,copyTail,copyBit,Code.writes,Atom.writes]
@[simp] theorem copyLimited_writes (i j k : Fin r) : (copyLimited j k).writes i = decide (i = k) := by simp [copyLimited]
@[simp] theorem seekOne_writes (i j : Fin r) : (seekOne j).writes i = false := rfl
@[simp] theorem decrement_writes (i j : Fin r) : (decrement j).writes i = decide (i = j) := by
  simp [decrement,fillLeft,Code.writes,Atom.writes]
@[simp] theorem bumpFixed_writes (i j : Fin r) : (bumpFixed j).writes i = decide (i = j) := by
  simp [bumpFixed,Code.writes,Atom.writes]
@[simp] theorem repeatPositive_writes (i j : Fin r) (p : Code r) :
    (repeatPositive j p).writes i = p.writes i := by simp [repeatPositive,Code.writes,Atom.writes]
@[simp] theorem ifZero_writes (i j : Fin r) (p q : Code r) :
    (ifZero j p q).writes i = (p.writes i || q.writes i) := by simp [ifZero,Code.writes,Atom.writes]
@[simp] theorem ifPred_writes (i j : Fin r) (p q : Code r) :
    (ifPred j p q).writes i = (p.writes i || q.writes i) := rfl
@[simp] theorem whilePred_writes (i j : Fin r) (p : Code r) :
    (whilePred j p).writes i = p.writes i := rfl
@[simp] theorem subUsing_writes (i j k : Fin r) :
    (subUsing j k).writes i = (decide (i = j) || decide (i = k)) := by simp [subUsing,subStep,Code.writes,Atom.writes]
@[simp] theorem addUsing_writes (i j k : Fin r) :
    (addUsing j k).writes i = (decide (i = j) || decide (i = k)) := by simp [addUsing,addStep,Code.writes,Atom.writes]
@[simp] theorem setPred_writes (i j : Fin r) (b : Bool) : (setPred j b).writes i = decide (i = j) := rfl

theorem quotient_unwritten (i q rem a b saved flag t u scratch : Fin r)
    (hq : i ≠ q) (hr : i ≠ rem) (hs : i ≠ saved) (hf : i ≠ flag)
    (ht : i ≠ t) (hu : i ≠ u) (hx : i ≠ scratch) :
    (quotient q rem a b saved flag t u scratch).writes i = false := by
  simp [quotient,le,subFrom,Code.writes,Atom.writes,hq,hr,hs,hf,ht,hu,hx]

end Macro

namespace Graph

def decodeTouched (b : Bool) : List Slot :=
  let f := fieldBank b
  [24,25,81,82,83,90,92,93,94,f.state,f.input,f.head,f.tape]

theorem decode_unwritten (b : Bool) (n i : Slot) (h : i ∉ decodeTouched b) :
    (decode (fieldBank b) n).writes i = false := by
  have cpK (j k : Slot) (hj : i ≠ j) : (cp j k).writes i = false := by
    by_cases h : j = k <;> simp [cp,h,hj,Code.writes,Atom.writes]
  cases b <;>
    simp only [decodeTouched,fieldBank,List.mem_cons,List.not_mem_nil,or_false,not_or] at h <;>
    obtain ⟨h24,h25,h81,h82,h83,h90,h92,h93,h94,hS,hI,hH,hT⟩ := h <;>
    simp only [if_true,if_false] at hS hI hH hT <;>
    simp [decode,fieldBank,dec,div,Code.writes,Atom.writes,h24,cpK _ _ h24,cpK _ _ h25,
      cpK _ _ hS,cpK _ _ hI,cpK _ _ hH,cpK _ _ hT,Macro.quotient_unwritten,h81,h82,h83,h90,h92,h93,h94] <;> tauto

end Graph
end Grid.Closed
