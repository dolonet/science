import Grid.CriterionValidation

/-! The combined test accepts exactly the nonempty, duplicate-free lists
defining a valid search in the whole-figure dictionary. Store the upper
endpoint of each feasible interval once before visiting the shift list. -/
namespace Grid.Criterion
open Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι]

noncomputable def check (n : V ι) (key pos : ℕ → ℕ) (a d l : List (V ι)) : Bool × ℕ :=
  let u := fun i => n i - (ends i d).1.2
  let c := ∑ i, ((ends i d).2+1)
  let r := run u ⟨0,key,pos⟩ l
  let t := test n a d univ.toList l.length
  ((!l.isEmpty && r.1) && t.1,c+r.2+t.2+4)

theorem checked {n : V ι} {A B : Finset (V ι)}
    (sep : Disjoint A B) (hd : (A ∪ B).Nonempty) (hl : low (A ∪ B)=0)
    {a d : List (V ι)} (na : a.Nodup) (ea : a.toFinset = A)
    (nd : d.Nodup) (ed : d.toFinset = A ∪ B) (key pos : ℕ → ℕ) (l : List (V ι)) :
    let r := check n key pos a d l
    (r.1=true ↔ l.Nodup ∧ Valid (screen n) A B l.toFinset ∧
      Dictionary (screen n) (table (screen n) A B l.toFinset)) := by
  let u := fun i => n i - (ends i d).1.2
  have he : fits (screen n) (A ∪ B) = screen u := by
    rw [feasible_rectangle hd,hl,sub_zero]
    have eq : n-high (A ∪ B) = u := by
      funext i
      simp only [u,(ends_eq i _ hd nd ed).1,Pi.sub_apply]
    rw [eq];rfl
  have hne : (!l.isEmpty) = true ↔ l.toFinset.Nonempty := by
    cases l with
    | nil => simp
    | cons x l => exact iff_of_true rfl ⟨x,by simp⟩
  have hv : (!l.isEmpty && (run u ⟨0,key,pos⟩ l).1) = true ↔
      l.Nodup ∧ Valid (screen n) A B l.toFinset := by
    rw [Bool.and_eq_true,hne,validate,← he]
    exact ⟨fun ⟨hne,hn,h⟩ => ⟨hn,sep,hd,hne,fun v hm =>
      (fits_iff hd).mp (h v (List.mem_toFinset.mp hm))⟩,
      fun ⟨hn,h⟩ => ⟨h.active,hn,fun _ hm => h.allowed (List.mem_toFinset.mpr hm)⟩⟩
  dsimp only [check]
  rw [Bool.and_eq_true,hv,and_assoc]
  refine and_congr_right (fun hn => and_congr_right (fun h => ?_))
  have hh := (measured_lists h hl na ea nd ed).1
  rwa [List.toFinset_card_of_nodup hn] at hh

theorem check_bound (n : V ι) (key pos : ℕ → ℕ) {A D : Finset (V ι)}
    (hd : D.Nonempty) (hs : A ⊆ D)
    {a d : List (V ι)} (na : a.Nodup) (ea : a.toFinset = A)
    (nd : d.Nodup) (ed : d.toFinset = D) (l : List (V ι)) :
    (check n key pos a d l).2 ≤
      9+Fintype.card ι*(12+6*D.card)+l.length*(17+10*Fintype.card ι) := by
  have hc := sum_le_card_nsmul univ (fun i => (ends i d).2+1) (2+2*D.card)
    (fun i _ => by change (ends i d).2+1 ≤ 2+2*D.card; have := (ends_eq i _ hd nd ed).2; omega)
  simp only [nsmul_eq_mul,card_univ,Nat.cast_id] at hc
  have ht : (test n a d univ.toList l.length).2 ≤ 4+Fintype.card ι*(10+4*D.card) := by
    unfold test
    split
    · exact le_trans (show 1 ≤ 4 by decide) (Nat.le_add_right _ _)
    · rename_i h
      have ha : A.Nonempty := by
        cases hh : a with
        | nil => simp [hh] at h
        | cons x l => rw [← ea,hh];exact ⟨x,by simp⟩
      have hc' := (loop_eq n ha hd na ea nd ed univ.toList).2.2
      rw [length_toList,card_univ] at hc'
      have hle := card_le_card hs
      have hm := Nat.mul_le_mul_left (Fintype.card ι)
        (show 10+2*A.card+2*D.card ≤ 10+4*D.card by omega)
      dsimp only
      omega
  have hr := run_bound (fun i => n i - (ends i d).1.2) ⟨0,key,pos⟩ l
  dsimp only [check]
  rw [show 12+6*D.card = (2+2*D.card)+(10+4*D.card) by omega,Nat.mul_add]
  omega


/-- In a RAM implementation both reads can be guarded. The first uses
the bounded address index. Only the occupied prefix can be examined by
the second read, even when the inverse table initially contains garbage. -/
theorem guarded (u v : V ι) (s : ShiftList.Store ℕ) :
    let r := radix u v univ.toList
    (r.1 && !(s.check r.2.1)) =
      if r.1 then
        if 1 ≤ s.pos r.2.1 ∧ s.pos r.2.1 ≤ s.size then
          !(decide (s.key (s.pos r.2.1) = r.2.1))
        else true
      else false := by
  dsimp only
  cases (radix u v univ.toList).1 with
  | false => rfl
  | true =>
    by_cases h₁ : 1 ≤ s.pos (radix u v univ.toList).2.1
    · by_cases h₂ : s.pos (radix u v univ.toList).2.1 ≤ s.size <;>
        simp [ShiftList.Store.check,h₁,h₂]
    · simp [ShiftList.Store.check,h₁]

end Grid.Criterion
