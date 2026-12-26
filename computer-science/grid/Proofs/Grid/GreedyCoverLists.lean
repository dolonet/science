import Grid.GreedyCoverOperations
import Mathlib.Data.List.ProdSigma

namespace Grid.GreedyCover
open Finset
variable {α : Type} [DecidableEq α]

/-- Binary inclusion choices in the order of the supplied distinct cells. -/
def subsetList : List α → List (Finset α)
  | [] => [∅]
  | x :: xs =>
    let ss := subsetList xs
    ss ++ ss.map (insert x)

theorem mem_subsetList {xs : List α} {S : Finset α} : S ∈ subsetList xs ↔ S ⊆ xs.toFinset := by
  induction xs generalizing S with
  | nil => simp [subsetList, subset_empty]
  | cons x xs ih =>
    rw [subsetList]
    dsimp only
    rw [List.mem_append, List.mem_map, List.toFinset_cons]
    constructor
    · rintro (hs | ⟨R, hr, rfl⟩)
      · exact (ih.mp hs).trans (subset_insert _ _)
      · exact insert_subset (mem_insert_self _ _) ((ih.mp hr).trans (subset_insert _ _))
    · intro hs
      by_cases hh : x ∈ S
      · refine Or.inr ⟨S.erase x, ih.mpr ?_, insert_erase hh⟩
        intro y hy
        exact (mem_insert.mp (hs (mem_of_mem_erase hy))).resolve_left (mem_erase.mp hy).1
      · refine Or.inl (ih.mpr fun y hy => ?_)
        exact (mem_insert.mp (hs hy)).resolve_left (fun e => hh (e ▸ hy))

theorem subsetList_nodup {xs : List α} (h : xs.Nodup) : (subsetList xs).Nodup := by
  induction xs with
  | nil => simp [subsetList]
  | cons x xs ih =>
    obtain ⟨hne, hn⟩ := List.nodup_cons.mp h
    have absent (S : Finset α) (hS : S ∈ subsetList xs) : x ∉ S :=
      fun hx => hne (List.mem_toFinset.mp (mem_subsetList.mp hS hx))
    have no_repeats := ih hn
    rw [subsetList]
    dsimp only
    refine no_repeats.append (no_repeats.map_on ?_) (List.disjoint_left.mpr ?_)
    · intro A hA B hB e
      have hh := congrArg (·.erase x) e
      simpa only [erase_insert (absent A hA), erase_insert (absent B hB)] using hh
    · intro A hA hB
      obtain ⟨B, _, rfl⟩ := List.mem_map.mp hB
      exact absent _ hA (mem_insert_self _ _)

variable {G : Type} [LinearOrderedAddCommGroup G]

/-- Try each cell as the image of the least prescribed cell. -/
def feasibleList (xs : List G) (D : Finset G) : List G :=
  if hd : D.Nonempty then
    (xs.map (· - D.min' hd)).filter fun v => decide (shift D v ⊆ xs.toFinset)
  else []

theorem mem_feasibleList {xs : List G} {D : Finset G} (hD : D.Nonempty) {v : G} :
    v ∈ feasibleList xs D ↔ v ∈ fits xs.toFinset D := by
  have hA : D.min' hD ∈ D := min'_mem _ _
  rw [feasibleList, dif_pos hD, fits_one_cell hD hA]
  simp [List.mem_filter, List.mem_map, List.mem_toFinset, mem_image]

theorem feasibleList_nodup {xs : List G} (h : xs.Nodup) (D : Finset G) :
    (feasibleList xs D).Nodup := by
  unfold feasibleList
  split
  · exact (h.map (fun _ _ he => sub_left_injective he)).filter _
  · simp

theorem feasibleList_length_le (xs : List G) (D : Finset G) :
    (feasibleList xs D).length ≤ xs.length := by
  unfold feasibleList
  split
  · exact (List.length_filter_le _ _).trans_eq (List.length_map _ _)
  · simp

def startsList (xs : List G) (D : Finset G) (b : Bool) : List (Finset G) :=
  if b then [(feasibleList xs D).toFinset] else
    (subsetList (feasibleList xs D)).filter fun T => decide T.Nonempty

theorem mem_startsList {xs : List G} {D T : Finset G} {b : Bool} (hd : D.Nonempty) :
    T ∈ startsList xs D b ↔ T ∈ choices xs.toFinset D b := by
  have he : (feasibleList xs D).toFinset = fits xs.toFinset D := by
    ext v
    exact List.mem_toFinset.trans (mem_feasibleList hd)
  cases b
  · simp [startsList, choices, List.mem_filter, mem_subsetList, mem_subsets, he, and_comm]
  · simp [startsList, choices, he]

theorem startsList_nodup {xs : List G} (h : xs.Nodup) (D : Finset G) (b : Bool) :
    (startsList xs D b).Nodup := by
  cases b
  · exact (subsetList_nodup (feasibleList_nodup h D)).filter _
  · simp [startsList]

/-- Executable enumeration in the order of the input list, without table deduplication. -/
def descriptionList (xs : List G) (b : Bool) : List (Description G) :=
  ((subsetList xs).filter fun D => decide D.Nonempty).bind fun D =>
    (((subsetList (xs.filter fun x => decide (x ∈ D))).product (startsList xs D b))).map
      (Sigma.mk D)

theorem mem_descriptionList {xs : List G} {b : Bool} {d : Description G} :
    d ∈ descriptionList xs b ↔ d ∈ descriptions xs.toFinset b := by
  obtain ⟨D, A, T⟩ := d
  rw [descriptionList, List.mem_bind, mem_descriptions]
  have sub_eq (hD : D ⊆ xs.toFinset) : (xs.filter fun x => decide (x ∈ D)).toFinset = D := by
    ext x
    simp [List.mem_toFinset, List.mem_filter]
    exact fun hx => List.mem_toFinset.mp (hD hx)
  constructor
  · rintro ⟨D', hm, hp⟩
    obtain ⟨a, ha, e⟩ := List.mem_map.mp hp
    cases e
    obtain ⟨hsub, hD⟩ := List.mem_filter.mp hm
    have hs := mem_subsetList.mp hsub
    have hd : D.Nonempty := decide_eq_true_eq.mp hD
    obtain ⟨hA, hT⟩ := List.mem_product.mp ha
    exact ⟨mem_subsets.mpr ⟨hd, hs⟩,
      mem_powerset.mpr (by simpa only [sub_eq hs] using mem_subsetList.mp hA),
      (mem_startsList hd).mp hT⟩
  · rintro ⟨hD, hA, hT⟩
    obtain ⟨hd, hsub⟩ := mem_subsets.mp hD
    exact ⟨D, List.mem_filter.mpr ⟨mem_subsetList.mpr hsub, decide_eq_true hd⟩,
      List.mem_map.mpr ⟨(A, T), List.mem_product.mpr ⟨
        mem_subsetList.mpr (by simpa only [sub_eq hsub] using mem_powerset.mp hA),
        (mem_startsList hd).mpr hT⟩, rfl⟩⟩

theorem descriptionList_nodup {xs : List G} (hxs : xs.Nodup) (b : Bool) :
    (descriptionList xs b).Nodup := by
  rw [descriptionList, List.nodup_bind]
  constructor
  · intro D _
    exact ((subsetList_nodup (hxs.filter _)).product (startsList_nodup hxs D b)).map
      (fun a c he => by cases he; rfl)
  · apply List.Pairwise.imp (R := (· ≠ ·)) ?_ ((subsetList_nodup hxs).filter _)
    intro D E ne
    apply List.disjoint_left.mpr
    intro a ha he
    obtain ⟨a', _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨e', _, eq⟩ := List.mem_map.mp he
    exact ne (congrArg Sigma.fst eq).symm

theorem descriptionList_length {xs : List G} (hxs : xs.Nodup) (b : Bool) :
    (descriptionList xs b).length = placedCount xs.toFinset b := by
  have he : (descriptionList xs b).toFinset = descriptions xs.toFinset b := by
    ext d
    exact List.mem_toFinset.trans mem_descriptionList
  rw [← descriptions_card, ← he, List.toFinset_card_of_nodup (descriptionList_nodup hxs b)]

def candidateList (xs : List G) (b : Bool) (U : Finset (Finset G)) :
    List (Finset (Finset G)) :=
  ((descriptionList xs b).map (evaluate xs.toFinset)).filter fun F => decide (F ⊆ U)

theorem mem_candidateList {xs : List G} {b : Bool} {U : Finset (Finset G)}
    {F : Finset (Finset G)} :
    F ∈ candidateList xs b U ↔ F ∈ eligibleTables xs.toFinset b U := by
  rw [candidateList, List.mem_filter, eligibleTables, mem_filter, ← tables_from_descriptions]
  simp [List.mem_map, mem_image, mem_descriptionList]

theorem candidateList_length {xs : List G} (hxs : xs.Nodup) (b : Bool) (U : Finset (Finset G)) :
    (candidateList xs b U).length ≤ placedCount xs.toFinset b :=
  (List.length_filter_le _ _).trans_eq (by rw [List.length_map, descriptionList_length hxs])

/-- An executable greedy search from the coordinates of the window and its positive rows. -/
def executablePlan (xs : List G) (b : Bool) (U : Finset (Finset G)) :
    List (Finset (Finset G)) :=
  run (candidateList xs b U) U.card U

end Grid.GreedyCover
