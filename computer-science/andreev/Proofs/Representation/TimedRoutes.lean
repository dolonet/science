import RoutePredicate

namespace Andreev.Bit

open Andreev.Word

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {K : I → Type} [∀ i, Field (K i)] [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]
  {e : ∀ i, Numbering (K i)} {L : I → ℕ}

/-- A common choice of coefficient, sampled rows and routes. The time
bounds apply to the very tables certified by the load and length bounds. -/
theorem FieldTime.routeTable (field : FieldTime x e)
    (len : WordTime x (fun i => marks (L i))) (hl : ∀ i, 1 ≤ L i)
    (hlen : ∀ i, Fintype.card (K i) ≤ 2^L i)
    (hq : ∀ i, 2 + 4*(10*L i)^2 ≤ Fintype.card (K i)) :
    ∃ (c : ∀ i, K i) (S : ∀ i, Finset (Option (K i)))
      (r : ∀ i, Option (K i) → Option (K i) → Finset (Option (K i))),
      ValueTime x e c ∧ TestTime x (fun i => (e i).option) (fun i a => a ∈ S i) ∧
      RouteTime x e r ∧ ∀ i, c i ≠ 0 ∧ c i ^ 6 ≠ 1 ∧ Table (c i) (S i) (r i) (34*L i+1) := by
  obtain ⟨t,hc,hw⟩ := field.shortFamily len hl hlen hq
  obtain ⟨S,hs,hh⟩ := field.chooseLight hc hw
  have n := field.size.option
  obtain ⟨m,hm,balanced⟩ := (field.images hc hw).meetTable n hs (fun i => (hh i).2)
  obtain ⟨f,hf,hit⟩ := field.walkIndex hc hw hs hm (fun i a ha b hb =>
    (Finset.mem_inter.mp ((balanced i).1 a ha b hb)).1)
  obtain ⟨g,hg,back⟩ := field.walkIndex hc hw hs (hm.swapDom n n n) (fun i b hb a ha =>
    (Finset.mem_inter.mp ((balanced i).1 a ha b hb)).2)
  refine ⟨_,S,_,hc,hs,field.joinTrails hc hw hf hg,fun i =>
    ⟨(t i).nz,(t i).sixth,?_⟩⟩
  exact table_of_indices (t i).nz (t i).w (fun a => Nat.add_le_add_right ((t i).bound a) 1)
    (S i) (hh i).1 (fun a b => m i (a,b)) (balanced i)
    (fun a b => f i (a,b)) (fun b a => g i (b,a)) (hit i) (back i)

#print axioms FieldTime.routeTable

end Andreev.Bit
