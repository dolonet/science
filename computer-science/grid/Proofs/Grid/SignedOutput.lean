import Grid.SignedGuard

/-! The row test as a list of grid terms, with separate bounds for each sign. -/
namespace Grid.Complexity.Guard
open Finset Row Succinct

variable {m : ℕ}

def edge (a b : Fin (m+3)) : Step m := ⟨{a},{b}⟩
def join (a b c : Fin (m+3)) : Step m := ⟨{a,b},{c}⟩
def fork (a b c : Fin (m+3)) : Step m := ⟨{a},{b,c}⟩

def guarded (Q : Finset (Step m)) :=
  insert (⟨{t m},∅⟩ : Step m) (insert (edge (s m) (r m))
    (((univ.erase (s m)).image (fun i => edge i (s m))) ∪ Q))

def place (u : Step m) : Cube :=
  ⟨u.pos.image (fun i => idx i.val),u.neg.image (fun i => idx i.val)⟩

def output (Q : Finset (Step m)) := prune ((guarded Q).image place)

theorem place_iff (u : Step m) (x : Image (m+3)) :
    (place u).holds (support x) ↔ fires u x := by
  simp [Isolation.Term.holds,place,image_subset_iff,disjoint_left,fires]

theorem place_on (Q : Finset (Step m)) :
    ∀ u ∈ (guarded Q).image place, u.pos ⊆ cells (m+3) ∧ u.neg ⊆ cells (m+3) := by
  intro u hu
  obtain ⟨v,_,rfl⟩ := mem_image.mp hu
  simp [place,image_subset_iff]

theorem output_eq (Q : Finset (Step m)) :
    models (cells (m+3)) (output Q) = rowTable (test Q) := by
  rw [output,(clean_prune (place_on Q)).2.1]
  symm
  apply (rowTable_ext (fun _ h => mem_powerset.mpr (mem_models.mp h).1)).mpr
  intro x
  rw [mem_models,and_iff_right (support_sub x)]
  simp only [mem_image,guarded,mem_insert,mem_union,mem_erase,mem_univ,and_true,
    exists_exists_and_eq_and,place_iff,test]
  simp [fires,edge,or_and_right,exists_or]
  exact or_congr_right or_left_comm

def bounded {G : Type} (p q d : ℕ) (u : Isolation.Term G) :=
  u.pos.card ≤ p ∧ u.neg.card ≤ q ∧ u.width ≤ d

theorem basic_edge (a b : Fin (m+3)) : bounded 1 1 2 (edge a b) := by
  simp [bounded,edge,Isolation.Term.width]

theorem basic_join (a b c : Fin (m+3)) : bounded 2 1 3 (join a b c) := by
  have hh : ({a,b} : Finset _).card ≤ 2 := (card_insert_le ..).trans (by simp)
  simp [bounded,join,Isolation.Term.width,hh]

theorem basic_fork (a b c : Fin (m+3)) : bounded 1 2 3 (fork a b c) := by
  have hh : ({b,c} : Finset _).card ≤ 2 := (card_insert_le ..).trans (by simp)
  simp [bounded,fork,Isolation.Term.width,hh]
  omega

theorem bounded.mono {G : Type} {p q d P R D : ℕ} {u : Isolation.Term G}
    (h : bounded p q d u) (hp : p ≤ P) (hq : q ≤ R) (hd : d ≤ D) :
    bounded P R D u := ⟨h.1.trans hp,h.2.1.trans hq,h.2.2.trans hd⟩


theorem output_spec {Q : Finset (Step m)} {p q d : ℕ}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hd : 2 ≤ d) (hb : ∀ u ∈ Q, bounded p q d u) :
    Clean (cells (m+3)) (output Q) ∧ (output Q).card ≤ m + 4 + Q.card ∧
    ∀ u ∈ output Q, bounded p q d u := by
  obtain ⟨hc,_,hs⟩ := clean_prune (place_on Q)
  refine ⟨hc,hs.trans (card_image_le.trans ?_),?_⟩
  · unfold guarded
    rw [show m + 4 + Q.card = (m+2+Q.card).succ.succ by omega]
    refine (card_insert_le ..).trans (Nat.succ_le_succ ((card_insert_le ..).trans
      (Nat.succ_le_succ ((card_union_le ..).trans
        ((Nat.add_le_add_right card_image_le _).trans ?_)))))
    simp [card_erase_of_mem]
  · intro u hu
    obtain ⟨v,hv,rfl⟩ := mem_image.mp (mem_filter.mp hu).1
    have hh : bounded p q d v := by
      simp only [guarded,mem_insert,mem_union,mem_image] at hv
      rcases hv with rfl|rfl|⟨i,_,rfl⟩|h
      · exact bounded.mono (by simp [bounded,Isolation.Term.width]) hp hq hd
      · exact (basic_edge ..).mono hp hq hd
      · exact (basic_edge ..).mono hp hq hd
      · exact hb _ h
    exact ⟨card_image_le.trans hh.1,card_image_le.trans hh.2.1,
      (Nat.add_le_add card_image_le card_image_le).trans hh.2.2⟩

def represents (Q : Finset (Step m)) (P : Prop) :=
  let X := cells (m+3)
  let f := models X (output Q)
  (∀ mode, f ∈ Recognition.family (length (m+3)) mode ↔ P) ∧
    (Grid.Dictionary X f ↔ P) ∧ (White.Closed X f ↔ P)

theorem represent {Q : Finset (Step m)} (hp : proper Q) {P : Prop}
    (h : ¬ possible Q ↔ P) : represents Q P := by
  unfold represents
  dsimp only
  rw [output_eq,← h]
  exact ⟨searches_iff hp,dictionary_iff hp,invariance_iff hp⟩

end Grid.Complexity.Guard
