import PaperMenuCost

namespace Andreev.Paper

open Andreev.Bit.PaperGraph

/-- Lemma 2. One table is chosen before the tests. All four machines
run in time polynomial in the field order plus the graph size. -/
theorem lemma2 : Supplies (fun i : {i : Request // i.ComparisonRoom} => i.val) :=
  supplies (fun i => i.val.comparison_cap_lt i.property)
    (Request.comparisons _ (fun i => i.property))

/-- Lemma 9. Restriction to characteristic at least five. -/
theorem lemma9 : Supplies
    (fun i : {i : Request // 5 ≤ i.p ∧ i.ComparisonRoom} => i.val) :=
  supplies (fun i => i.val.comparison_cap_lt i.property.2)
    (Request.comparisons_char_ge_five _ (fun i => i.property.1) (fun i => i.property.2))

/-- Lemma 12. The linear range uses all three bounds, including the
characteristic-dependent gap at the upper end of the degree interval. -/
theorem lemma12 : Supplies (fun i : {i : Request // i.LinearRoom} => i.val) :=
  supplies (fun i => i.val.linear_cap_lt i.property)
    (Request.linearComparisons _ (fun i => i.property))

#print axioms lemma2
#print axioms lemma9
#print axioms lemma12

end Andreev.Paper
