import Grid.CriterionRadix

/-!
# Appendix A. Checking a list of shifts

Only valid addresses are passed to the store. Two array reads, three
comparisons, the connecting Boolean operations, one size increment,
two array writes and loop control fit in sixteen elementary steps beyond
the digit scan. The inverse table need never be cleared.
-/
namespace Grid.Criterion
open Finset ShiftList
variable {ι : Type} [Fintype ι] [DecidableEq ι]

noncomputable def run (u : V ι) : Store ℕ → List (V ι) → Bool × ℕ
  | _, [] => (true,1)
  | s,v::l =>
    let r := radix u v univ.toList
    if r.1 && !(s.check r.2.1) then
      let t := run u (s.append r.2.1) l
      (t.1,t.2+r.2.2+16)
    else (false,r.2.2+16)

theorem run_bound (u : V ι) (s : Store ℕ) (l : List (V ι)) :
    (run u s l).2 ≤ 1+l.length*(17+10*Fintype.card ι) := by
  induction l generalizing s with
  | nil => simp [run]
  | cons v l ih =>
    specialize ih (s.append (radix u v univ.toList).2.1)
    have h := (radix_spec u v univ.toList).2
    rw [length_toList,card_univ] at h
    rw [run,List.length_cons,Nat.succ_mul]
    dsimp only
    split <;> dsimp only <;> omega

theorem run_iff (u : V ι) (s : Store ℕ) (l : List (V ι)) :
    (run u s l).1 = true ↔ (∀ v ∈ l, v ∈ screen u) ∧
        Store.validate (fun _ => true) s (l.map (index u)) = true := by
  induction l generalizing s with
  | nil => simp [run,Store.validate]
  | cons v l ih =>
    have h : (radix u v univ.toList).1 = true ↔ v ∈ screen u := by
      simp only [(radix_spec u v univ.toList).1,mem_toList,mem_univ,forall_true_left,mem_screen]
      rfl
    simp only [run,List.map_cons,List.forall_mem_cons,Store.validate,Bool.and_eq_true,
      h,true_and,index]
    unfold index at ih
    split
    · rename_i hn
      rw [ih]
      tauto
    · tauto

theorem validate (u : V ι) (key pos : ℕ → ℕ) (l : List (V ι)) :
    (run u ⟨0,key,pos⟩ l).1 = true ↔ l.Nodup ∧ ∀ v ∈ l, v ∈ screen u := by
  rw [run_iff,Store.uninitialized]
  constructor
  · exact fun ⟨h,nd,_⟩ => ⟨List.Nodup.of_map _ nd,h⟩
  rintro ⟨nd,h⟩
  exact ⟨h,nd.map_on (fun _ ha _ hb => index_inj (h _ ha) (h _ hb)),fun _ _ => rfl⟩

theorem shift_check {n : V ι} {D : Finset (V ι)}
    (hd : D ∈ shapes (axes ι) (screen n)) (key pos : ℕ → ℕ) (l : List (V ι)) :
    let r := run (n-sides D+1) ⟨0,key,pos⟩ l
    (r.1=true ↔ l.Nodup ∧ ∀ v ∈ l, v ∈ fits (screen n) D) ∧
    r.2 ≤ 1+l.length*(17+10*Fintype.card ι) := by
  rw [shape_fits hd]
  exact ⟨validate _ _ _ _,run_bound _ _ _⟩

theorem address_bound {n v : V ι} {D : Finset (V ι)}
    (hd : D ∈ shapes (axes ι) (screen n)) (hv : v ∈ fits (screen n) D) :
    index (n-sides D+1) v < (screen n).card := by
  rw [shape_fits hd] at hv
  apply lt_of_lt_of_le (index_lt hv)
  rw [← screen_card]
  apply card_le_card
  intro x hx
  exact mem_screen.mpr fun i => by
    have hu := mem_screen.mp hx i
    have hh := mem_screen.mp (shape_bounds hd) i
    simp only [Pi.add_apply,Pi.sub_apply,Pi.one_apply] at hu
    omega

end Grid.Criterion
