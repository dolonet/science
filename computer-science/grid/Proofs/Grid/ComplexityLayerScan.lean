import Grid.ComplexityTraversal

/-!
# Appendix A. Online selection of the extreme layers

A run visits consecutive ranks, including the first successful one.
A nonempty table has a minimum-weight witness. That witness determines
the stopping point of the reverse scan, so the two traces are disjoint.
The order inside each layer is immaterial.
-/

namespace Grid.Recognition.Scan
open Finset
variable {G : Type} [DecidableEq G] {X E : Finset G} {f : Finset (Finset G)}

def rankSet (X : Finset G) (w : Finset G → ℕ) (k : ℕ) :=
  X.powerset.filter (fun E => w E = k)

noncomputable def run (X : Finset G) (f : Finset (Finset G)) (w : Finset G → ℕ) :
    ℕ → ℕ → Finset (Finset G) × List (Finset G)
  | _, 0 => (∅,[])
  | k, r+1 =>
    let S := rankSet X w k
    let H := S.filter (· ∈ f)
    if H = ∅ then
      let out := run X f w (k+1) r
      (out.1, S.toList ++ out.2)
    else (H,S.toList)

theorem mem_rank {w : Finset G → ℕ} {k : ℕ} :
    E ∈ rankSet X w k ↔ E ⊆ X ∧ w E = k := by
  simp [rankSet]

theorem hits (X : Finset G) (f : Finset (Finset G)) (w : Finset G → ℕ) (k r : ℕ) :
    E ∈ (run X f w k r).1 ↔ E ∈ f ∧ E ∈ (run X f w k r).2 := by
  induction r generalizing k with
  | zero => simp [run]
  | succ r ih =>
    rw [run]
    try dsimp only
    split
    · rename_i h
      rw [ih,List.mem_append,mem_toList]
      refine ⟨fun hs => ⟨hs.1,Or.inr hs.2⟩,?_⟩
      rintro ⟨he,hz|hz⟩
      · have : E ∈ (rankSet X w k).filter (· ∈ f) := mem_filter.mpr ⟨hz,he⟩
        simp [h] at this
      · exact ⟨he,hz⟩
    · simp [and_comm]

theorem trace (hf : ∀ F ∈ f, F ⊆ X) (w : Finset G → ℕ) (k r : ℕ) :
    E ∈ (run X f w k r).2 ↔
      E ⊆ X ∧ k ≤ w E ∧ w E < k+r ∧ ∀ F ∈ f, k ≤ w F → w E ≤ w F := by
  induction r generalizing k with
  | zero =>
    simp only [run,List.not_mem_nil,false_iff]
    rintro ⟨_,_,_,_⟩
    omega
  | succ r ih =>
    rw [run]
    try dsimp only
    split
    · rename_i h
      have hm (F) (hF : F ∈ f) : w F ≠ k := by
        intro he
        have : F ∈ (rankSet X w k).filter (· ∈ f) :=
          mem_filter.mpr ⟨mem_rank.mpr ⟨hf _ hF,he⟩,hF⟩
        simp [h] at this
      rw [List.mem_append,mem_toList, mem_rank,ih]
      constructor
      · rintro (⟨hs,he⟩|⟨hs,h1,h2,h3⟩)
        · exact ⟨hs,he.ge,by omega,fun _ _ h => he.le.trans h⟩
        · exact ⟨hs,by omega,by omega,fun F hF hle => h3 _ hF (by have := hm _ hF; omega)⟩
      · rintro ⟨hs,h1,h2,h3⟩
        by_cases he : w E = k
        · exact Or.inl ⟨hs,he⟩
        · exact Or.inr ⟨hs,by omega,by omega,fun F hF hle => h3 _ hF (by omega)⟩
    · rename_i h
      obtain ⟨F,hF⟩ := nonempty_iff_ne_empty.mpr h
      obtain ⟨hS,hF⟩ := mem_filter.mp hF
      have he := (mem_rank.mp hS).2
      rw [mem_toList,mem_rank]
      refine ⟨fun h => ⟨h.1,h.2.ge,by omega,fun _ _ hz => h.2.le.trans hz⟩,?_⟩
      rintro ⟨hs,h1,_,h3⟩
      have := h3 F hF he.ge
      exact ⟨hs,by omega⟩

theorem once (hf : ∀ F ∈ f, F ⊆ X) (w : Finset G → ℕ) (k r : ℕ) :
    (run X f w k r).2.Nodup := by
  induction r generalizing k with
  | zero => simp [run]
  | succ r ih =>
    rw [run]
    try dsimp only
    split
    · rw [List.nodup_append]
      refine ⟨nodup_toList _,ih _,List.disjoint_left.mpr ?_⟩
      intro E he he'
      have h := (mem_rank.mp (mem_toList.mp he)).2
      have h' := ((trace hf w _ _).mp he').2.1
      omega
    · exact nodup_toList _

noncomputable def up (X : Finset G) (f : Finset (Finset G)) := run X f card 0 (X.card+1)
noncomputable def down (X : Finset G) (f : Finset (Finset G)) (p : ℕ) :=
  run X f (fun E => X.card-E.card) 0 (X.card-p)

theorem up_trace (hf : ∀ F ∈ f, F ⊆ X) :
    E ∈ (up X f).2 ↔ E ⊆ X ∧ ∀ F ∈ f, E.card ≤ F.card := by
  rw [up,trace hf]
  simp only [Nat.zero_le,zero_add,true_implies,true_and]
  exact and_congr_right (fun hs => and_iff_right (Nat.lt_succ.mpr (card_le_card hs)))

theorem down_trace (hf : ∀ F ∈ f, F ⊆ X) (p : ℕ) :
    E ∈ (down X f p).2 ↔ E ⊆ X ∧ p < E.card ∧ ∀ F ∈ f, F.card ≤ E.card := by
  rw [down,trace hf]
  simp only [Nat.zero_le,zero_add,true_implies,true_and]
  apply and_congr_right
  intro hs
  have he := card_le_card hs
  constructor
  · rintro ⟨h,h'⟩
    refine ⟨by omega,fun F hF => ?_⟩
    have := card_le_card (hf _ hF)
    have := h' _ hF
    omega
  · rintro ⟨h,h'⟩
    exact ⟨by omega,fun F hF => Nat.sub_le_sub_left (h' _ hF) _⟩

theorem up_eq [AddCommGroup G] (hf : ∀ F ∈ f, F ⊆ X) :
    (up X f).1 = lowerList f := by
  ext E
  have hh : E ∈ (up X f).1 ↔ E ∈ f ∧ E ∈ (up X f).2 := hits ..
  rw [hh,up_trace hf,mem_lower,Lower]
  exact and_congr_right fun he => and_iff_right (hf _ he)

noncomputable def top (X : Finset G) (f : Finset (Finset G)) (p : ℕ) (cache : Finset (Finset G)) :=
  let H := (down X f p).1
  (if H = ∅ then cache else H).image (fun E => X \ E)

theorem down_hit (hf : ∀ F ∈ f, F ⊆ X) (p : ℕ) :
    E ∈ (down X f p).1 ↔ E ∈ f ∧ p < E.card ∧ ∀ F ∈ f, F.card ≤ E.card := by
  have hh : E ∈ (down X f p).1 ↔ E ∈ f ∧ E ∈ (down X f p).2 := hits ..
  rw [hh,down_trace hf]
  exact and_congr_right fun he => and_iff_right (hf _ he)

theorem top_eq [AddCommGroup G] {P Q : Finset G} (hf : ∀ F ∈ f, F ⊆ X)
    (hp : Lower f P) (hq : Q ∈ f) (hmax : ∀ F ∈ f, F.card ≤ Q.card) :
    top X f P.card (up X f).1 = upperList X f := by
  unfold top upperList
  dsimp only
  congr 1
  ext E
  simp only [mem_filter]
  by_cases he : (down X f P.card).1 = ∅
  · rw [if_pos he,up_eq hf,mem_lower]
    have hq' : Q.card ≤ P.card := by
      by_contra h
      have : Q ∈ (down X f P.card).1 :=
        (down_hit hf _).mpr ⟨hq,lt_of_not_ge h,hmax⟩
      simp [he] at this
    exact ⟨fun h => ⟨h.1,fun F hF => (hmax F hF).trans (hq'.trans (hp.2 _ h.1))⟩,
      fun h => ⟨h.1,fun F hF => (hmax _ h.1).trans (hq'.trans (hp.2 _ hF))⟩⟩
  · rw [if_neg he,down_hit hf]
    obtain ⟨F,hF⟩ := nonempty_iff_ne_empty.mpr he
    obtain ⟨hF,hl,_⟩ := (down_hit hf _).mp hF
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,hl.trans_le (h.2 _ hF),h.2⟩⟩



variable [AddCommGroup G]

theorem min_sample (hf : ∀ F ∈ f, F ⊆ X) (hn : f.Nonempty) :
    Lower f (sample (up X f).1) := by
  rw [up_eq hf,← mem_lower]
  obtain ⟨P,hp,hm⟩ := exists_min_image f card hn
  exact sample_mem ⟨P,mem_lower.mpr ⟨hp,hm⟩⟩

noncomputable def summary (X : Finset G) (f : Finset (Finset G)) :=
  let L := (up X f).1
  if L = ∅ then (∅,∅) else (L,top X f (sample L).card L)

theorem summary_eq (hf : ∀ F ∈ f, F ⊆ X) :
    summary X f = (lowerList f, upperList X f) := by
  unfold summary
  by_cases hn : f.Nonempty
  · have hp := min_sample hf hn
    obtain ⟨Q,hq,hm⟩ := exists_max_image f card hn
    have hl : (up X f).1 ≠ ∅ :=
      (show (up X f).1.Nonempty from ⟨_,by rw [up_eq hf,mem_lower]; exact hp⟩).ne_empty
    rw [if_neg hl,top_eq hf hp hq hm,up_eq hf]
  · rw [up_eq hf,not_nonempty_iff_eq_empty.mp hn]
    simp [lowerList,upperList]

noncomputable def middle (X : Finset G) (p q : ℕ) :=
  (X.powerset.filter (fun E => p < E.card ∧ E.card < q)).toList

noncomputable def plan (X : Finset G) (f : Finset (Finset G)) (p q : ℕ) :=
  (up X f).2 ++ (down X f p).2 ++ middle X p q

theorem plan_once {P Q : Finset G} (hf : ∀ F ∈ f, F ⊆ X)
    (hp : Lower f P) (hq : Q ∈ f) : (plan X f P.card Q.card).Nodup := by
  have hu : (up X f).2.Nodup := once hf _ _ _
  have hd : (down X f P.card).2.Nodup := once hf _ _ _
  rw [plan,List.nodup_append,List.nodup_append]
  refine ⟨⟨hu,hd,List.disjoint_left.mpr ?_⟩,nodup_toList _,List.disjoint_left.mpr ?_⟩
  · intro E he he'
    exact (Nat.not_lt_of_ge (((up_trace hf).mp he).2 P hp.1)) ((down_trace hf _).mp he').2.1
  · intro E he he'
    obtain ⟨_,h1,h2⟩ := mem_filter.mp (mem_toList.mp he')
    rcases List.mem_append.mp he with h|h
    · exact (Nat.not_lt_of_ge (((up_trace hf).mp h).2 P hp.1)) h1
    · exact (Nat.not_lt_of_ge (((down_trace hf _).mp h).2.2 Q hq)) h2

theorem plan_all {P Q : Finset G} (hf : ∀ F ∈ f, F ⊆ X)
    (hp : Lower f P) (hmax : ∀ F ∈ f, F.card ≤ Q.card) :
    E ∈ plan X f P.card Q.card ↔ E ⊆ X := by
  rw [plan,List.mem_append,List.mem_append,up_trace hf,down_trace hf,
    middle,mem_toList,mem_filter,mem_powerset]
  constructor
  · rintro ((h|h)|h) <;> exact h.1
  · intro hs
    rcases le_or_lt E.card P.card with hl|hl
    · exact Or.inl (Or.inl ⟨hs,fun F h => hl.trans (hp.2 F h)⟩)
    rcases le_or_lt Q.card E.card with hg|hg
    · exact Or.inl (Or.inr ⟨hs,hl,fun F h => (hmax F h).trans hg⟩)
    · exact Or.inr ⟨hs,hl,hg⟩

theorem plan_length {P Q : Finset G} (hf : ∀ F ∈ f, F ⊆ X)
    (hp : Lower f P) (hq : Q ∈ f) (hmax : ∀ F ∈ f, F.card ≤ Q.card) :
    (plan X f P.card Q.card).length = 2^X.card := by
  have eq : (plan X f P.card Q.card).toFinset = X.powerset := by
    ext E
    rw [List.mem_toFinset,plan_all hf hp hmax,mem_powerset]
  rw [← List.toFinset_card_of_nodup (plan_once hf hp hq),eq,card_powerset]

theorem zero_length (X : Finset G) :
    (up X ∅).2.Nodup ∧ (up X ∅).2.length = 2^X.card := by
  have h : ∀ E ∈ (∅ : Finset (Finset G)), E ⊆ X := by simp
  have hs : (up X ∅).2.Nodup := once h _ _ _
  have eq : (up X ∅).2.toFinset = X.powerset := by
    ext E
    simp [up_trace h]
  exact ⟨hs,by rw [← List.toFinset_card_of_nodup hs,eq,card_powerset]⟩

/-- Only candidates that pass both extreme-list tests enter the last scan.
On this branch its weight thresholds equal the ranks actually observed. -/
theorem thresholds {A B T : Finset G} (hf : ∀ F ∈ f, F ⊆ X)
    (hv : Valid X A B T) (he : summary X f = (T.image (shift A), T.image (shift B))) :
    ∃ P Q, Lower f P ∧ Q ∈ f ∧ (∀ F ∈ f, F.card ≤ Q.card) ∧
      P.card = A.card ∧ Q.card = X.card-B.card := by
  rw [summary_eq hf, Prod.mk.injEq] at he
  obtain ⟨v,hv'⟩ := hv.active
  have hp : Lower f (shift A v) := by
    rw [← mem_lower,he.1]
    exact mem_image_of_mem _ hv'
  have hu : Upper X f (shift B v) := by
    rw [← mem_upper,he.2]
    exact mem_image_of_mem _ hv'
  obtain ⟨Q,hq,hc,hm⟩ := hu
  refine ⟨_,Q,hp,hq,hm,shift_card ..,?_⟩
  have h := congrArg card hc
  rw [shift_card,card_sdiff (hf _ hq)] at h
  have := card_le_card (hf _ hq)
  omega

theorem checked_plan {A B T : Finset G} (hf : ∀ F ∈ f, F ⊆ X)
    (hv : Valid X A B T) (he : summary X f = (T.image (shift A), T.image (shift B))) :
    let l := plan X f A.card (X.card-B.card)
    l.Nodup ∧ l.length = 2^X.card ∧ ∀ E, E ∈ l ↔ E ⊆ X := by
  obtain ⟨P,Q,hp,hq,hm,ha,hb⟩ := thresholds hf hv he
  rw [← ha,← hb]
  exact ⟨plan_once hf hp hq,plan_length hf hp hq hm,fun _ => plan_all hf hp hm⟩

end Grid.Recognition.Scan

