import VisitCells

namespace Andreev.Direct

theorem first_packet {F : Type} [Field F] {d M : ℕ} (e : Fin (M+1) ↪ F)
    (root : Fin M) (p : Route d M) (f : Place d → F) :
    passFirst e root p f ↔ ∃ v : Fin M → Fin M, begins root v ∧
      rowAt f ⟨0,by omega⟩ = initialPacket e (cityWord p.path v) := by
  constructor
  · intro pass
    choose v values roots using first_pass_at e root p f pass
    refine ⟨v,roots,?_⟩
    funext i b
    cases b
    · by_cases onPath : ∃ j, p.path j = i
      · obtain ⟨j,rfl⟩ := onPath
        simpa [rowAt,initialPacket,city_at,firstSite] using values j
      · have off : ¬∃ j, firstSite p j = (⟨0,by omega⟩,i,false) :=
          fun ⟨j,h⟩ => onPath ⟨j,congrArg (fun u : Place d => u.2.1) h⟩
        have test := pass (⟨0,by omega⟩,i,false) rfl
        rw [firstTest,indexOfCity,dif_neg off] at test
        simpa [rowAt,initialPacket,city_off _ _ _ onPath] using test
    · have off : ¬∃ j, firstSite p j = (⟨0,by omega⟩,i,true) := by
        rintro ⟨j,h⟩
        cases congrArg (fun u : Place d => u.2.2) h
      have test := pass (⟨0,by omega⟩,i,true) rfl
      rw [firstTest,indexOfCity,dif_neg off] at test
      simpa [rowAt,initialPacket] using test
  · rintro ⟨v,hroot,start⟩ u hu
    cases index : indexOfCity p u with
    | some j =>
      rw [← index_first p u j index,firstTest,first_index]
      exact ⟨⟨v j,first_at e p v f start j,hroot j⟩,
        fun h => ⟨v ⟨j.val+1,h⟩,next_at e p v f start j h⟩⟩
    | none =>
      rcases u with ⟨t,i,b⟩
      have ht : t = ⟨0,by omega⟩ := Fin.ext hu
      rw [ht] at index ⊢
      have value := congrFun (congrFun start i) b
      rw [firstTest,index]
      cases b
      · have off : ¬∃ j, p.path j = i := by
          rintro ⟨j,rfl⟩
          change indexOfCity p (firstSite p j) = none at index
          rw [first_index] at index
          contradiction
        simpa [rowAt,initialPacket,city_off _ _ _ off] using value
      · simpa [rowAt,initialPacket] using value

#print axioms Andreev.Direct.first_packet

end Andreev.Direct
