import Grid.ComplexityStream

/-!
# Appendix A. A capped recognizer returning the normalized triple

The final pass examines only the middle ranks of a full traversal.
All comparisons in that pass use its computed survivor mask.
-/

namespace Grid.Recognition.DFS
open Finset
variable {G : Type} [AddCommGroup G] [DecidableEq G]
variable {X A B T : Finset G} {f L H : Finset (Finset G)}

def compare (X : Finset G) (f : Finset (Finset G)) (A B T : Finset G) :=
  ∀ E S, (E,S) ∈ (visit X A B T none).leaves →
    A.card < E.card → E.card < X.card-B.card → (E ∈ f ↔ S.Nonempty)

theorem compare_iff :
    compare X f A B T ↔
      ∀ E ∈ Scan.middle X A.card (X.card-B.card),
        E ∈ f ↔ (survivors A B T E X.toList).Nonempty := by
  have he (E S : Finset G) : (E,S) ∈ (visit X A B T none).leaves ↔
      E ⊆ X ∧ S = survivors A B T E X.toList := by
    rw [visit,leaf_spec A B none (start X) (Subset.rfl : T ⊆ T)]
    simp [Target,Extends]
  simp only [compare,Scan.middle,he,mem_toList,mem_filter,mem_powerset]
  constructor
  · intro h E hx
    exact h E _ ⟨hx.1,rfl⟩ hx.2.1 hx.2.2
  · rintro h E S ⟨hs,rfl⟩ h1 h2
    exact h E ⟨hs,h1,h2⟩

abbrev Description (G : Type) := Finset G × Finset G × Finset G

def good (o : Anchor G) (X : Finset G) (r : Restriction G)
    (L H : Finset (Finset G)) (c : Description G) :=
  let (A,B,T) := c
  Valid X A B T ∧ o.loc (A ∪ B) = 0 ∧ r A B T ∧
    L = T.image (shift A) ∧ H = T.image (shift B)

noncomputable def recognize (o : Anchor G) (X : Finset G) (f : Finset (Finset G))
    (r : Restriction G) : Option (Description G) := by
  classical
  exact match buffers X f with
    | none => none
    | some (L,H) =>
      let c := recover o L H
      if good o X r L H c then
        if compare X f c.1 c.2.1 c.2.2 then some c else none
      else none

theorem two_guards (P Q : Prop) [Decidable P] [Decidable Q] {α : Type} (x : α) :
    (if P then if Q then some x else none else none).isSome = true ↔ P ∧ Q := by
  by_cases hp : P <;> by_cases hq : Q <;> simp [hp,hq]

theorem recognize_success (o : Anchor G) (hf : ∀ F ∈ f, F ⊆ X) (r : Restriction G) :
    (recognize o X f r).isSome = true ↔ Recognized o X f r := by
  classical
  rw [← Scan.proposition15_test o hf r,recognize,buffers_eq hf,Scan.test]
  generalize Scan.summary X f = C
  obtain ⟨L,H⟩ := C
  dsimp only
  generalize hb : recover o L H = c
  obtain ⟨A,B,T⟩ := c
  by_cases hl : L.card ≤ X.card
  · by_cases hh : H.card ≤ X.card
    · simp [hl,hh,hb,two_guards,good,compare_iff,and_assoc]
    · simp [hl,hh]
  · simp [hl]

theorem recognize_output (o : Anchor G) (hf : ∀ F ∈ f, F ⊆ X) (r : Restriction G)
    (c : Description G) (hc : recognize o X f r = some c) :
    c = recover o (lowerList f) (upperList X f) := by
  classical
  rw [recognize,buffers_eq hf,Scan.summary_eq hf] at hc
  dsimp only at hc
  split_ifs at hc
  simp_all
  split_ifs at hc
  simp_all

theorem recognize_exact (o : Anchor G) (hf : ∀ F ∈ f, F ⊆ X) (r : Restriction G) :
    recognize o X f r = some (A,B,T) ↔
      Valid X A B T ∧ o.loc (A ∪ B) = 0 ∧ r A B T ∧ f = table X A B T := by
  constructor
  · intro hc
    have hh := (recognize_success o hf r).mp (by simp [hc])
    obtain ⟨P,Q,R,hv,hn,hr,rfl⟩ := hh
    have he := recognize_output o hf r _ hc
    rw [recover_table o hv hn] at he
    rw [Prod.mk.injEq,Prod.mk.injEq] at he
    obtain ⟨rfl,rfl,rfl⟩ := he
    exact ⟨hv,hn,hr,rfl⟩
  · rintro ⟨hv,hn,hr,rfl⟩
    have hh := (recognize_success o hf r).mpr ⟨A,B,T,hv,hn,hr,rfl⟩
    cases hc : recognize o X (table X A B T) r with
    | none => simp [hc] at hh
    | some c =>
      have he := recognize_output o hf r _ hc
      rw [recover_table o hv hn] at he
      rw [he]

end Grid.Recognition.DFS

