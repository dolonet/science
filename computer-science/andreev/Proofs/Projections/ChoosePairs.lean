import OrbitPool

namespace Andreev.Two

open Finset

theorem SquareField.choose_pairs {F K I : Type} [Field F] [Field K]
    [Fintype F] [Fintype K] [Algebra F K] [DecidableEq K] [Fintype I]
    (q : SquareField F K) (r : I → Reflection F)
    (room : 2 * Fintype.card I + 2 ≤ Fintype.card F) :
    ∃ t : I → K, (∀ i, t i ∈ q.pool (r i)) ∧
      Function.Injective (fun p : I × Bool => if p.2 then q.σ (t p.1) else t p.1) := by
  classical
  let endpoint (x : K) (b : Bool) : K := if b then q.σ x else x
  have swap (x : K) (b : Bool) : endpoint x (!b) = q.σ (endpoint x b) := by
    cases b <;> simp [endpoint, q.invol]
  have endpoint_injective {x : K} (hne : q.σ x ≠ x) :
      Function.Injective (endpoint x) := by
    intro b c h
    cases b <;> cases c
    · rfl
    · exact (hne h.symm).elim
    · exact (hne h).elim
    · rfl
  have select (s : Finset I) : ∃ t : I → K, (∀ i ∈ s, t i ∈ q.pool (r i)) ∧
      ∀ p p' : I × Bool, p.1 ∈ s → p'.1 ∈ s →
        endpoint (t p.1) p.2 = endpoint (t p'.1) p'.2 → p = p' := by
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ => 0, by simp, by simp⟩
    | @insert i s hi ih =>
      obtain ⟨t, ht, hinj⟩ := ih
      -- Exclude the endpoints of every pair previously assigned.
      let used := (s ×ˢ (univ : Finset Bool)).image
        (fun p => endpoint (t p.1) p.2)
      have used_card : used.card ≤ s.card * 2 := by
        dsimp only [used]
        refine card_image_le.trans ?_
        rw [card_product, card_univ, Fintype.card_bool]
      have smaller : s.card + 1 ≤ Fintype.card I := by
        rw [← card_insert_of_not_mem hi, ← card_univ]
        exact card_le_card (subset_univ _)
      have lt : used.card < (q.pool (r i)).card := by
        have pool_card := q.pool_card (r i)
        omega
      obtain ⟨x, hx, hx_unused⟩ : ∃ x ∈ q.pool (r i), x ∉ used := by
        by_contra! h
        exact (not_le_of_gt lt) (card_le_card h)
      have hx_partner_unused : q.σ x ∉ used := by
        intro h
        obtain ⟨p, hp, he⟩ := mem_image.mp h
        apply hx_unused
        refine mem_image.mpr ⟨(p.1, !p.2), ?_, ?_⟩
        · exact mem_product.mpr ⟨(mem_product.mp hp).1, mem_univ _⟩
        · change endpoint (t p.1) (!p.2) = x
          rw [swap]
          change q.σ (endpoint (t p.1) p.2) = x
          rw [show endpoint (t p.1) p.2 = q.σ x from he, q.invol]
      have fresh (p : I × Bool) (hp : p.1 ∈ s) (b : Bool) :
          endpoint x b ≠ endpoint (t p.1) p.2 := by
        intro h
        have hmem : endpoint x b ∈ used :=
          mem_image.mpr ⟨p, mem_product.mpr ⟨hp, mem_univ _⟩, h.symm⟩
        cases b
        · exact hx_unused hmem
        · exact hx_partner_unused hmem
      refine ⟨fun j => if j = i then x else t j, ?_, ?_⟩
      · intro j hj
        rcases mem_insert.mp hj with rfl | hj
        · simpa using hx
        · have hji : j ≠ i := fun e => hi (e ▸ hj)
          simpa [hji] using ht j hj
      · intro p p' hp hp' h
        rcases mem_insert.mp hp with he | hs
        · rcases mem_insert.mp hp' with he' | hs'
          · have hb := endpoint_injective (q.partner _ hx).2 (by simpa [he, he'] using h)
            exact Prod.ext (he.trans he'.symm) hb
          · have ne' : p'.1 ≠ i := fun e => hi (e ▸ hs')
            exact (fresh p' hs' p.2 (by simpa [he, ne'] using h)).elim
        · have ne : p.1 ≠ i := fun e => hi (e ▸ hs)
          rcases mem_insert.mp hp' with he' | hs'
          · exact (fresh p hs p'.2 (by simpa [ne, he'] using h.symm)).elim
          · have ne' : p'.1 ≠ i := fun e => hi (e ▸ hs')
            exact hinj p p' hs hs' (by simpa [ne, ne'] using h)
  obtain ⟨t, ht, hinj⟩ := select univ
  exact ⟨t, fun i => ht i (mem_univ i), fun {p p'} h =>
    hinj p p' (mem_univ _) (mem_univ _) h⟩

#print axioms SquareField.choose_pairs

end Andreev.Two
