import Grid.Failure

/-! Section 3. Scan the coordinates of the black list and the entire
mask. Count a minimum and a maximum for each record, two endpoint tests,
Boolean gates and interval arithmetic on every axis. -/
namespace Grid.Criterion
open Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι]
abbrev V (ι : Type) := ι → ℤ

def scan (i : ι) (a : V ι) : List (V ι) → (ℤ × ℤ) × ℕ
  | [] => ((a i,a i),1)
  | x::xs =>
    let r := scan i a xs
    ((min (x i) r.1.1,max (x i) r.1.2),r.2+2)

theorem scan_le (i : ι) (a : V ι) (l : List (V ι)) (b : ℤ) :
    (b ≤ (scan i a l).1.1 ↔ b ≤ a i ∧ ∀ x ∈ l, b ≤ x i) ∧
    ((scan i a l).1.2 ≤ b ↔ a i ≤ b ∧ ∀ x ∈ l, x i ≤ b) ∧
    (scan i a l).2 = 1+2*l.length := by
  induction l with
  | nil => simp [scan]
  | cons x l ih =>
    simp only [ge_iff_le] at *
    simp only [scan,le_min_iff,max_le_iff,ih.1,ih.2.1,ih.2.2,List.forall_mem_cons,
      List.length_cons]
    exact ⟨by tauto,by tauto,by omega⟩

def ends (i : ι) : List (V ι) → (ℤ × ℤ) × ℕ
  | [] => ((0,0),1)
  | a::l => scan i a l

theorem ends_eq (i : ι) (U : Finset (V ι)) (hu : U.Nonempty)
    {L : List (V ι)} (hn : L.Nodup) (he : L.toFinset = U) :
    (ends i L).1 = (low U i, high U i) ∧
    (ends i L).2 ≤ 1+2*U.card := by
  cases h : L with
  | nil => obtain ⟨a,ha⟩ := hu
           have h' := List.mem_toFinset.mp (he.symm ▸ ha : a ∈ L.toFinset)
           simp [h] at h'
  | cons a l =>
    have hm (x) : x ∈ U ↔ x = a ∨ x ∈ l := by rw [← he,List.mem_toFinset,h,List.mem_cons]
    have hl : L.length = U.card := by rw [← he,List.toFinset_card_of_nodup hn]
    rw [h,List.length_cons] at hl
    have e (b : ℤ) := scan_le i a l b
    have leq (b : ℤ) : b ≤ (scan i a l).1.1 ↔ b ≤ low U i := by
      rw [(e b).1]
      obtain ⟨x,hx,ex⟩ := (low_spec hu i).1
      constructor
      · rintro ⟨p,q⟩
        rw [← ex]
        rcases (hm x).mp hx with rfl|hh
        · exact p
        exact q _ hh
      intro hb
      exact ⟨hb.trans ((low_spec hu i).2 _ ((hm _).mpr (Or.inl rfl))),
        fun x hx => hb.trans ((low_spec hu i).2 x ((hm _).mpr (Or.inr hx)))⟩
    have heq (b : ℤ) : (scan i a l).1.2 ≤ b ↔ high U i ≤ b := by
      rw [(e b).2.1]
      obtain ⟨x,hx,ex⟩ := (high_spec hu i).1
      constructor
      · rintro ⟨p,q⟩
        rw [← ex]
        rcases (hm x).mp hx with rfl|hh
        · exact p
        exact q _ hh
      intro hb
      exact ⟨((high_spec hu i).2 _ ((hm _).mpr (Or.inl rfl))).trans hb,
        fun x hx => ((high_spec hu i).2 x ((hm _).mpr (Or.inr hx))).trans hb⟩
    refine ⟨Prod.ext (le_antisymm ((leq _).mp le_rfl) ((leq _).mpr le_rfl))
      (le_antisymm ((heq _).mpr le_rfl) ((heq _).mp le_rfl)),?_⟩
    rw [ends,(e 0).2.2]
    omega

def loop (n : V ι) (a d : List (V ι)) : List ι → Bool × ℕ × ℕ
  | [] => (true,1,1)
  | i::l =>
    let x := ends i a
    let y := ends i d
    let r := loop n a d l
    (decide (x.1=y.1) && r.1,(n i-y.1.2).toNat*r.2.1,r.2.2+x.2+y.2+8)

theorem loop_eq (n : V ι) {A D : Finset (V ι)} (ha : A.Nonempty)
    (hd : D.Nonempty) {a d : List (V ι)} (na : a.Nodup) (ea : a.toFinset = A)
    (nd : d.Nodup) (ed : d.toFinset = D) (l : List ι) :
    let r := loop n a d l
    (r.1 = true ↔ ∀ i ∈ l, (low A i,high A i) = (low D i,high D i)) ∧
    r.2.1 = (l.map (fun i => ((n - sides D + 1) i).toNat)).prod ∧
    r.2.2 ≤ 1+l.length*(10+2*A.card+2*D.card) := by
  dsimp only
  induction l with
  | nil => simp [loop]
  | cons i l ih =>
    obtain ⟨ea,ca⟩ := ends_eq i A ha na ea
    obtain ⟨ed,cd⟩ := ends_eq i D hd nd ed
    simp only [loop,ea,ed,Bool.and_eq_true,decide_eq_true_eq,List.forall_mem_cons,
      ih.1,ih.2.1,List.map_cons,List.prod_cons,List.length_cons]
    rw [Nat.succ_mul l.length]
    exact ⟨trivial,by simp [sides,sub_add_eq_sub_sub],by omega⟩


theorem compare_hulls {A D : Finset (V ι)} (ha : A.Nonempty) (hd : D.Nonempty) :
    (∀ i, (low A i, high A i) = (low D i, high D i)) ↔ hull A = hull D := by
  constructor
  · intro h
    rw [hull,hull,show low A = low D from funext (fun i => congrArg Prod.fst (h i)),
      show high A = high D from funext (fun i => congrArg Prod.snd (h i))]
  intro e i
  have p := rect_ends (ha.mono (subset_hull ha))
  have q := rect_ends (hd.mono (subset_hull hd))

  have a := (mem_rect.mp (e ▸ p.1 : low A ∈ hull D) i).1
  have b := (mem_rect.mp (e ▸ p.2 : high A ∈ hull D) i).2
  have c := (mem_rect.mp (e.symm ▸ q.1 : low D ∈ hull A) i).1
  have d := (mem_rect.mp (e.symm ▸ q.2 : high D ∈ hull A) i).2
  exact Prod.ext (le_antisymm c a) (le_antisymm b d)

def test (n : V ι) (a d : List (V ι)) (l : List ι) (w : ℕ) : Bool × ℕ :=
  if a.isEmpty then (false,1) else
    let r := loop n a d l
    (decide (w=r.2.1) && r.1,r.2.2+3)

theorem measured_lists {n : V ι} {A B T : Finset (V ι)} (h : Valid (screen n) A B T)
    (hl : low (A ∪ B) = 0) {a d : List (V ι)} (na : a.Nodup) (ea : a.toFinset = A)
    (nd : d.Nodup) (ed : d.toFinset = A ∪ B) :
    let r := test n a d univ.toList T.card
    (r.1=true ↔ Dictionary (screen n) (table (screen n) A B T)) ∧
    r.2 ≤ 4+14*Fintype.card ι*(A ∪ B).card := by
  dsimp only
  rw [cardinal_test h hl]
  by_cases ha : A.Nonempty
  · have ne : a.isEmpty = false := by
      cases hA : a with
      | nil => simp [hA] at ea; exact (ha.ne_empty ea.symm).elim
      | cons => rfl
    obtain ⟨e,p,c⟩ := loop_eq n ha h.mask na ea nd ed univ.toList
    rw [← List.prod_toFinset _ (nodup_toList _),toList_toFinset] at p
    have hh := compare_hulls ha h.mask
    simp only [mem_toList, mem_univ,forall_true_left] at e
    simp only [test,ne,Bool.false_eq_true,if_false,Bool.and_eq_true,decide_eq_true_eq,
      p,ha,true_and,e,hh]
    refine ⟨Iff.rfl,?_⟩
    rw [length_toList,card_univ] at c
    have sub := card_le_card (subset_union_left (s₁:=A) (s₂:=B))
    have b := card_pos.mpr h.mask
    have hc := Nat.mul_le_mul_left (Fintype.card ι)
      (show 10+2*A.card+2*(A ∪ B).card ≤ 14*(A ∪ B).card by omega)
    rw [← mul_assoc, mul_comm (Fintype.card ι) 14] at hc
    omega
  · have he := not_nonempty_iff_eq_empty.mp ha
    have emp : a = [] := by simpa [he] using ea
    simp [test,emp,he]; exact le_trans (show 1 ≤ 4 by decide) (Nat.le_add_right _ _)

theorem measured {n : V ι} {A B T : Finset (V ι)} (h : Valid (screen n) A B T)
    (hl : low (A ∪ B) = 0) :
    let r := test n A.toList (A ∪ B).toList univ.toList T.card
    (r.1=true ↔ Dictionary (screen n) (table (screen n) A B T)) ∧
    r.2 ≤ 4+14*Fintype.card ι*(A ∪ B).card :=
  measured_lists h hl (nodup_toList _) (toList_toFinset _)
    (nodup_toList _) (toList_toFinset _)

end Grid.Criterion
