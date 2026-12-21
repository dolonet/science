import LaneSites
import ReverseTime
import ProductNumber

namespace Andreev.Bit

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {d : I → ℕ} {a : ∀ i, Lane (d i)} {p : ∀ i, PackSite (d i)}

private theorem wordWidth {h : I → ℕ}
    (w : WordTime x (fun i => marks (portWidth (h i)))) :
    WordTime x (fun i => marks (2 ^ h i)) := by
  refine (w.div (WordTime.fixed x (marks 4))).congr (fun _ => rfl) ?_
  intro i
  simp [portWidth]

theorem ValueTime.cell (ha : ValueTime x (fun i => laneNumber (d i)) a)
    (depth : WordTime x (fun i => marks (d i)))
    (w : WordTime x (fun i => marks (portWidth (d i)))) :
    ValueTime x (fun i => siteNumber (d i)) (fun i => (a i).cell) := by
  have height := ha.height w
  have level := depth.sub height
  have heightWidth := wordWidth (w.portBelow height (fun i => (a i).level))
  have levelWidth := w.twoBelow level (fun i => Nat.sub_le _ _)
  have block := (ha.position w).div (WordTime.fixed x (marks 4))
  have reverse := height.reverseBlock block heightWidth
  have word := (levelWidth.mul reverse).add (ha.path w)
  have residue := level.mod (WordTime.fixed x (marks 64))
  exact ValueTime.pair
    (e := fun i => Numbering.fin (2 ^ d i)) (f := fun _ => Numbering.fin 64)
    (a := fun i => (a i).cell.1) (b := fun i => (a i).cell.2)
    word residue (WordTime.fixed x (marks 64))

theorem ValueTime.place (ha : ValueTime x (fun i => laneNumber (d i)) a)
    (depth : WordTime x (fun i => marks (d i)))
    (w : WordTime x (fun i => marks (portWidth (d i)))) :
    ValueTime x (fun i => placeNumber (d i)) (fun i => (a i).place) := by
  have slot := (depth.sub (ha.height w)).div (WordTime.fixed x (marks 64))
  have port := (ha.position w).mod (WordTime.fixed x (marks 4))
  exact ValueTime.pair
    (e := fun i => Numbering.fin (packSlots (d i))) (f := fun _ => Numbering.fin 4)
    (a := fun i => (a i).place.1) (b := fun i => (a i).place.2)
    slot port (WordTime.fixed x (marks 4))

theorem ValueTime.nextSite (ha : ValueTime x (fun i => siteNumber (d i)) p)
    (w : WordTime x (fun i => marks (portWidth (d i)))) (b : Bool) :
    ValueTime x (fun i => siteNumber (d i)) (fun i => (p i).next b) := by
  have residueSize : SizeTime x (fun _ => Numbering.fin 64) :=
    WordTime.fixed x (marks 64)
  have coord := ValueTime.fst ha residueSize
  have residue := ValueTime.snd ha residueSize
  have wordSize := wordWidth w
  have nextCoord := (((WordTime.fixed x (marks 2)).mul coord).add
    (WordTime.fixed x (marks b.toNat))).mod wordSize
  have nextResidue := (WordTime.add residue (WordTime.fixed x (marks 1))).mod residueSize
  exact ValueTime.pair
    (e := fun i => Numbering.fin (2 ^ d i)) (f := fun _ => Numbering.fin 64)
    (a := fun i => ((p i).next b).1) (b := fun i => ((p i).next b).2)
    nextCoord nextResidue residueSize

#print axioms Andreev.Bit.ValueTime.cell
#print axioms Andreev.Bit.ValueTime.place
#print axioms Andreev.Bit.ValueTime.nextSite

end Andreev.Bit
