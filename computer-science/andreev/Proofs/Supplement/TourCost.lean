import SlottedPairs
import CheckPairStep
import VectorMark

namespace Andreev.ShortTour

open Andreev.VNP

def passCost (M d B : ℕ) :=
  100000 * 2^d * (B+1)^2 + (stepCost d B + 100 * (M*M + 2^d + 1) + 1) + 1

def slotCount (d : ℕ) := (d^2+1) * (2^d * (2 * 4))

def verifierCost (M d B : ℕ) :=
  (M*M + slotCount d * B) + (passCost M d B + stampCost (slotCount d) B + 1) + 3

theorem slot_count (d : ℕ) :
    Fintype.card (Slot d) = slotCount d := by
  simp only [Slot, Andreev.Direct.TimeIndex, Andreev.Direct.Position, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_bool, slotCount]

#print axioms slot_count

end Andreev.ShortTour
