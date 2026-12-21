import PaperGraphBounds
import ColorPresented
import TreeRoutes

namespace Andreev.Bit.PaperGraph

open Andreev.Network Andreev.Routing DG285.Membership.FieldInput Polynomial

namespace Request

abbrev Table (i : Request) := GraphTable (watchGraph i.graph) (AdjoinRoot i.f) i.k

abbrev TableTime {I : Type*} (s : I → Request) (r : ∀ j, (s j).Table) :=
  GraphTableTime (fun j => (s j).word) (fun j => Numbering.fin (s j).n)
    (fun j => watchNum (Numbering.fin (s j).n) (Numbering.fin (s j).m))
    (fun j => (s j).number) r

variable {I : Type*} (s : I → Request)

/-- One word supplies all inputs for Lemma 2. The resulting table family
is shared by every subsequent choice of edge tests. -/
theorem comparisons (h : ∀ j, (s j).ComparisonRoom) : ∃ r, TableTime s r := by
  apply (graphTime s).allComparisons (p := fun j => (s j).p) (f := fun j => (s j).f)
    (fun j => (s j).monic) (baseTime s) (degreeTime s) (lowerTime s) (orderTime s)
    (capTime s) (lengthTime s) (fun j => (s j).L_pos) (fun j => (s j).order_le_pow_L)
  intro j
  simpa only [Fintype.card_fin] using (s j).comparison_budget (h j)

/-- Lemma 9 is the characteristic-at-least-five case of Lemma 2. -/
theorem comparisons_char_ge_five (_large : ∀ j, 5 ≤ (s j).p)
    (h : ∀ j, (s j).ComparisonRoom) : ∃ r, TableTime s r :=
  comparisons s h

/-- Apply the linear construction in Lemma 12 to the same explicit format. -/
theorem linearComparisons (h : ∀ j, (s j).LinearRoom) : ∃ r, TableTime s r := by
  classical
  letI : ∀ j, Fintype (AdjoinRoot (s j).f) := fun j => residueFintype (s j).f (s j).monic
  letI : ∀ j, CharP (AdjoinRoot (s j).f) (s j).p := fun j =>
    charP_of_injective_algebraMap' (ZMod (s j).p) (AdjoinRoot (s j).f) (s j).p
  have field := fieldTime s
  have coord := colorCoordinates (fun j => (s j).monic) (baseTime s) (degreeTime s) (orderTime s)
  have card (j : I) := card_residue (s j).f (s j).monic
  apply (graphTime s).generalLinear (p := fun j => (s j).p)
    (h := fun j => (s j).f.natDegree) field (prime_field_time (baseTime s))
    (baseTime s) (degreeTime s) (field.primeEmbed (baseTime s))
    (fun j => (AdjoinRoot.powerBasisAux' (s j).monic).equivFun) coord
    (capTime s) card (lengthTime s) (fun j => (s j).L_pos)
  · intro j
    rw [card j]
    exact (s j).order_le_pow_L
  · intro j
    left
    simpa only [Fintype.card_fin, card] using (s j).linear_budget (h j)

/-- Routing uses the same serialized data with the cap fixed to zero. -/
noncomputable def routingWord (i : Request) : List Bool :=
  ({ i with k := 0 } : Request).word

theorem routingWord_length (i : Request) (h : i.RoutingRoom) :
    i.routingWord.length ≤ 15 * i.q ^ 2 :=
  routing_word_length ({ i with k := 0 } : Request) h rfl

/-- Lemma 5 constructs the route and separate trees from the serialized
instance even when no degree cap is specified. -/
theorem routing (h : ∀ j, (s j).RoutingRoom) :
    letI : ∀ j, DecidableEq (AdjoinRoot (s j).f) := fun _ => Classical.decEq _
    ∃ (c : ∀ j, AdjoinRoot (s j).f)
      (U : ∀ j, Fin (s j).n → Finset (Option (AdjoinRoot (s j).f)))
      (f : ∀ j, Fin (s j).m ↪ Option (AdjoinRoot (s j).f)),
      ValueTime (fun j => (s j).routingWord) (fun j => (s j).number) c ∧
      TestTime (fun j => (s j).routingWord)
        (fun j => (Numbering.fin (s j).n).prod (s j).number.option) (fun j p => p.2 ∈ U j p.1) ∧
      MapTime (fun j => (s j).routingWord)
        (fun j => Numbering.fin (s j).m) (fun j => (s j).number.option) (fun j a => f j a) ∧
      TestTime (fun j => (s j).routingWord)
        (fun j => (s j).number.option) (fun j a => a ∈ kept (U j) (f j)) ∧
      ∀ j, c j ≠ 0 ∧ c j ^ 6 ≠ 1 ∧ ForestPlacement (s j).graph (c j) (34 * (s j).L + 1) (U j) (f j) := by
  letI : ∀ j, DecidableEq (AdjoinRoot (s j).f) := fun _ => Classical.decEq _
  letI : ∀ j, Fintype (AdjoinRoot (s j).f) := fun j => residueFintype (s j).f (s j).monic
  let t (j : I) : Request := { s j with k := 0 }
  have card (j : I) := card_residue (s j).f (s j).monic
  apply (graphTime t).routeForest (fieldTime t) (lengthTime t) (fun j => (s j).L_pos)
  · intro j
    rw [card j]
    exact (s j).order_le_pow_L
  · intro j
    rw [card j]
    simpa only [Fintype.card_fin] using (s j).routing_budget (h j)

end Request

#print axioms Request.comparisons
#print axioms Request.comparisons_char_ge_five
#print axioms Request.linearComparisons
#print axioms Request.routingWord_length
#print axioms Request.routing

end Andreev.Bit.PaperGraph
