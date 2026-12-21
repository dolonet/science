import SmallGraph

namespace Andreev.Bit

/-- A single construction for every presented field satisfying the size promises. -/
theorem BuildInput.construct : ConstructGraph (fun i : BuildInput => i) := by
  have test : WordTime word (fun i => [truthBit (5 ≤ i.p)]) :=
    WordTime.ofDecide ((WordTime.fixed word (marks 5)).le
      (show WordTime word (fun i => marks i.p) from prime_time.size))
  unfold ConstructGraph
  refine GraphTableTime.cases test ?_ ?_
  · exact largeGraph (fun i : {i : BuildInput // 5 ≤ i.p} => i.val) (fun i => i.property)
  · refine smallGraph (fun i : {i : BuildInput // ¬5 ≤ i.p} => i.val) ?_
    intro i
    have ne : i.val.p ≠ 4 := by
      intro h
      have hp := i.val.hp.out
      rw [h] at hp
      exact (by decide : ¬Nat.Prime 4) hp
    have := i.property
    dsimp only
    omega

/-- Joint witnesses of Theorem 1. The input word specifies the field, its order,
the degree cap, the circuit and its size bound. The same table witnesses all
three polynomial-time guarantees. -/
theorem prescribed_time :
    ∃ w : Construction, RepresentationTime (fun i : BuildInput => i) w ∧
      RepresentationOrder (fun i : BuildInput => i) w ∧ BuildTime w := by
  obtain ⟨w, h⟩ := BuildInput.construct.representation
  exact ⟨w,h,h.order,h.build⟩

theorem prescribed_order :
    ∃ w : Construction, RepresentationOrder (fun i : BuildInput => i) w := by
  obtain ⟨w,_,time,_⟩ := prescribed_time
  exact ⟨w,time⟩

#print axioms BuildInput.construct
#print axioms prescribed_time
#print axioms prescribed_order

end Andreev.Bit
