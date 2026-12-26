import Grid.ComplexitySetup

/-! # Appendix A. Linking setup to capped execution

Each product of lists indexes a rectangular scan. The comparison counts
below sum over actual records and cells. Padding the domains with one
terminal record per list bounds loop overhead even for an absent colour.
-/
namespace Grid.Recognition.Setup
open Finset
open Complexity (Mode)
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℤ}
variable {X A B T : Finset (ι → ℤ)} {f L H : Finset (Finset (ι → ℤ))}

theorem cell_visits (L : Finset (Finset (ι → ℤ))) :
    ∑ E ∈ L, E.card ≤ load L := by
  apply le_trans _ (Nat.le_succ _)
  exact sum_le_sum (fun _ _ => Nat.le_succ _)

theorem origin_visits (L : Finset (Finset (ι → ℤ))) :
    (∑ E ∈ L, E.card) + (L ×ˢ L).card + (origins (axes ι) L).card + 2*(sample L).card
      ≤ align L := by
  rw [card_product]
  have ho : (origins (axes ι) L).card ≤ L.card := card_image_le
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (cell_visits L)
    (Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _))) (ho.trans (Nat.le_succ _)))
    (Nat.mul_le_mul_left 2 (Nat.le_succ _))

/-- The scan of a list of supports compares both inclusions of two sets.
The two directions in the family comparison give the other factor two. -/
theorem occurrence_visits (A T : Finset (ι → ℤ)) (L : Finset (Finset (ι → ℤ))) :
    (∑ _ ∈ T, ∑ E ∈ L, 4*(A ×ˢ E).card) ≤ pairWork A T L := by
  simp only [card_product,sum_const,smul_eq_mul,← mul_sum]
  calc
    _ ≤ slots T * (4 * (slots A * load L)) :=
      Nat.mul_le_mul (Nat.le_succ _) (Nat.mul_le_mul_left _ (Nat.mul_le_mul
        (Nat.le_succ _) (cell_visits L)))
    _ = _ := by unfold pairWork; ring

theorem feasibility_visits (X A B T : Finset (ι → ℤ)) :
    (A ×ˢ B).card + (T ×ˢ (A ∪ B) ×ˢ X).card ≤
      slots A * slots B + slots T * (slots A + slots B) * slots X := by
  simp only [card_product,mul_assoc]
  have hd : (A ∪ B).card ≤ slots A + slots B :=
    (card_union_le ..).trans (Nat.add_le_add (Nat.le_succ _) (Nat.le_succ _))
  exact Nat.add_le_add (Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _))
    (Nat.mul_le_mul (Nat.le_succ _) (Nat.mul_le_mul hd (Nat.le_succ _)))

theorem mask_visits (X A B T : Finset (ι → ℤ)) :
    (∑ b : Bool, (X ×ˢ T ×ˢ (if b then B else A)).card) ≤ compilation X A B T := by
  simp only [Fintype.sum_bool,if_true,Bool.false_eq_true,if_false,card_product,
    ← Nat.mul_add,compilation,Nat.mul_assoc]
  exact Nat.mul_le_mul (Nat.le_succ _) (Nat.mul_le_mul (Nat.le_succ _)
    (by unfold slots; omega))

def Precheck (n : ι → ℤ) (m : Mode) (L H : Finset (Finset (ι → ℤ))) :=
  let (A,B,T) := recover (axes ι) L H
  check n m L H A B T

noncomputable def prepare (n : ι → ℤ) (m : Mode) (L H : Finset (Finset (ι → ℤ))) :
    Option (DFS.Description (ι → ℤ)) × ℕ := by
  classical
  exact (if Precheck n m L H then some (recover (axes ι) L H) else none,meter n L H)

theorem prepare_eq (n : ι → ℤ) (m : Mode) (L H : Finset (Finset (ι → ℤ)))
    (c : DFS.Description (ι → ℤ)) :
    (prepare n m L H).1 = some c ↔
      c = recover (axes ι) L H ∧ DFS.good (axes ι) (screen n) (require n m) L H c := by
  classical
  have he : Precheck n m L H ↔
      DFS.good (axes ι) (screen n) (require n m) L H (recover (axes ι) L H) := by
    unfold Precheck
    generalize recover (axes ι) L H = z
    obtain ⟨A,B,T⟩ := z
    exact check_eq _
  unfold prepare
  dsimp only
  split
  · rename_i h
    exact ⟨fun e => ⟨(Option.some.inj e).symm,Option.some.inj e ▸ he.mp h⟩,
      fun h => congrArg some h.1.symm⟩
  · rename_i h
    refine iff_of_false (by simp) ?_
    rintro ⟨rfl,hg⟩
    exact h (he.mpr hg)

theorem from_buffers (hx : (screen n).Nonempty) (hf : ∀ F ∈ f, F ⊆ screen n)
    (hb : DFS.execBuffers (screen n) f = some (L,H)) (m : Mode) :
    (prepare n m L H).2 ≤ 50*slots (screen n)^6 ∧
    let (A,B,T) := recover (axes ι) L H
    Common n A ∧ Common n B ∧ Common n T := by
  obtain ⟨hl,hh,el,eh⟩ := DFS.buffer_sizes hf hb
  have hL : ∀ E ∈ L, E ⊆ screen n := by
    intro E he
    rw [el,mem_lower] at he
    exact hf _ he.1
  have hH : ∀ E ∈ H, E ⊆ screen n := by
    intro E he
    rw [eh,mem_upper] at he
    obtain ⟨F,_,rfl,_⟩ := he
    exact sdiff_subset _ _
  exact ⟨meter_bound hx hl hh hL hH,recover_common hL hH⟩

noncomputable def setup (n : ι → ℤ) (m : Mode) (f : Finset (Finset (ι → ℤ))) :=
  match DFS.execBuffers (screen n) f with
  | none => 0
  | some (L,H) => (prepare n m L H).2

theorem metered (hx : (screen n).Nonempty) (hf : ∀ F ∈ f, F ⊆ screen n)
    (m : Mode) (A B T : Finset (ι → ℤ)) :
    Fintype.card ι + setup n m f + DFS.visits (screen n) f A B T ≤
    Fintype.card ι + (50*2*6^6 + 10) * 2^(screen n).card := by
  have hc : setup n m f ≤ 50*slots (screen n)^6 := by
    unfold setup
    split
    · exact Nat.zero_le _
    · rename_i h
      exact (from_buffers hx hf h m).1
  have hb : setup n m f ≤ 50*2*6^6 * 2^(screen n).card := by
    apply hc.trans
    have hu := absorb_polynomial ((screen n).card+1) 6
    rw [pow_succ 2] at hu
    exact (Nat.mul_le_mul_left _ hu).trans (by ring_nf; exact le_rfl)
  rw [Nat.add_assoc,Nat.add_mul]
  exact Nat.add_le_add_left (Nat.add_le_add hb (DFS.visits_bound hf A B T).le) _

end Grid.Recognition.Setup

