import SelectCodes
import MatchColors

namespace Andreev.Bit

/-- A nonzero code selects an earlier source. All other codes return zero. -/
def leafBit (S : Fin 4 → Bool) (j c : Fin 4) : Bool :=
  if 1 ≤ c.val ∧ c.val ≤ j.val then S ⟨c.val - 1, by omega⟩ else false

noncomputable def ForwardMatch.leafCode (p : ForwardMatch 4) (j : Fin 4) : Fin 4 :=
  if truthBit (p.link 0 j) then 1
  else if truthBit (p.link 1 j) then 2
  else if truthBit (p.link 2 j) then 3
  else 0

private theorem leafBit_of_link (p : ForwardMatch 4) (S : Fin 4 → Bool)
    {i j c : Fin 4} (h : p.link i j) (hc : c.val = i.val + 1) :
    leafBit S j c = p.answer S j := by
  have earlier : i.val < j.val := p.forward i j h
  have guard : 1 ≤ c.val ∧ c.val ≤ j.val := by omega
  have index : (⟨c.val - 1, by omega⟩ : Fin 4) = i := Fin.ext (by
    change c.val - 1 = i.val
    omega)
  rw [leafBit, if_pos guard, index]
  apply Bool.eq_iff_iff.mpr
  rw [ForwardMatch.answer, truthBit_iff]
  constructor
  · intro hs
    exact ⟨i, h, hs⟩
  · rintro ⟨k, hk, hs⟩
    rwa [p.incoming k i j hk h] at hs

theorem ForwardMatch.routeLeaf (p : ForwardMatch 4) (S : Fin 4 → Bool) (j : Fin 4) :
    leafBit S j (p.leafCode j) = p.answer S j := by
  by_cases h0 : p.link 0 j
  · rw [ForwardMatch.leafCode, if_pos ((truthBit_iff _).mpr h0)]
    exact leafBit_of_link p S h0 rfl
  by_cases h1 : p.link 1 j
  · rw [ForwardMatch.leafCode, if_neg (fun h => h0 ((truthBit_iff _).mp h)),
      if_pos ((truthBit_iff _).mpr h1)]
    exact leafBit_of_link p S h1 rfl
  by_cases h2 : p.link 2 j
  · rw [ForwardMatch.leafCode, if_neg (fun h => h0 ((truthBit_iff _).mp h)),
      if_neg (fun h => h1 ((truthBit_iff _).mp h)), if_pos ((truthBit_iff _).mpr h2)]
    exact leafBit_of_link p S h2 rfl
  have unlinked (i : Fin 4) : ¬ p.link i j := by
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · intro h
      have earlier : (3 : Fin 4).val < j.val := p.forward _ _ h
      omega
  simp [ForwardMatch.leafCode, ForwardMatch.answer, truthBit, leafBit, unlinked]

theorem MatchTime.leafCode {I : Type*} {A : Type} [Fintype A] {x : I → List A}
    {p : I → ForwardMatch 4} (h : MatchTime x p) :
    MapTime x (fun _ => Numbering.fin 4) (fun _ => Numbering.fin 4)
      (fun i => (p i).leafCode) := by
  refine MapTime.build _ h.size h.size ?_
  intro J B _ y s j env arg
  have m := h.pull s env
  have code (c : Fin 4) : ValueTime y (fun _ => Numbering.fin 4) (fun _ => c) :=
    WordTime.fixed y (marks c.val)
  have link (c : Fin 4) : WordTime y (fun i => [truthBit ((p (s i)).link c (j i))]) :=
    m.edges.apply ((code c).pair arg m.size)
  exact ValueTime.cond (link 0) (code 1)
    (ValueTime.cond (link 1) (code 2) (ValueTime.cond (link 2) (code 3) (code 0)))

#print axioms leafBit
#print axioms ForwardMatch.leafCode
#print axioms ForwardMatch.routeLeaf
#print axioms MatchTime.leafCode

end Andreev.Bit
