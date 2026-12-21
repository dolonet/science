import TourTrace
import RouteOrder

namespace Andreev.Direct

open scoped Classical

variable {F : Type} [Field F] {d M : ℕ}

def firstSite (p : Route d M) (j : Fin M) : Place d :=
  (⟨0,by omega⟩,p.path j,false)

noncomputable def indexOfCity (p : Route d M) (u : Place d) : Option (Fin M) :=
  if h : ∃ j, firstSite p j = u then some h.choose else none

theorem first_index (p : Route d M) (j : Fin M) :
    indexOfCity p (firstSite p j) = some j := by
  have h : ∃ k, firstSite p k = firstSite p j := ⟨j,rfl⟩
  have hj : h.choose = j := p.path.injective (congrArg (fun u : Place d => u.2.1) h.choose_spec)
  rw [indexOfCity,dif_pos h,hj]

theorem index_first (p : Route d M) (u : Place d) (j : Fin M)
    (h : indexOfCity p u = some j) : firstSite p j = u := by
  unfold indexOfCity at h
  split at h
  · rename_i s
    rw [← Option.some.inj h]
    exact s.choose_spec
  · contradiction

def nextRead (p : Route d M) (j : Fin M) : List (Place d) :=
  if h : j.val+1 < M then [firstSite p ⟨j.val+1,h⟩] else []

def cityTest (e : Fin (M+1) ↪ F) (root j : Fin M) (x y : F) : Prop :=
  (∃ i : Fin M, x = e i.succ ∧ (j.val = 0 → i = root)) ∧
  (j.val+1 < M → ∃ k : Fin M, y = e k.succ)

def firstTest (e : Fin (M+1) ↪ F) (root : Fin M) (p : Route d M)
    (u : Place d) (x y : F) : Prop :=
  match indexOfCity p u with
  | none => x = if u.2.2 then 0 else e 0
  | some j => cityTest e root j x y

noncomputable def firstRead (p : Route d M) (u : Place d) : List (Place d) :=
  match indexOfCity p u with
  | none => []
  | some j => nextRead p j

def passFirst (e : Fin (M+1) ↪ F) (root : Fin M) (p : Route d M) (f : Place d → F) : Prop :=
  ∀ u : Place d, u.1.val = 0 → firstTest e root p u (f u) (((firstRead p u).map f).sum)

theorem first_neighbors (p : Route d M) (u v : Place d)
    (h : v ∈ firstRead p u) : Adjacent u v := by
  unfold firstRead at h
  cases eq : indexOfCity p u with
  | none => simp [eq] at h
  | some j =>
    rw [eq] at h
    change v ∈ nextRead p j at h
    unfold nextRead at h
    split at h
    · rename_i hj
      rw [List.mem_singleton] at h
      rw [h,← index_first p u j eq]
      exact Or.inr ⟨Or.inr ⟨rfl,rfl⟩,rfl,p.step j ⟨j.val+1,hj⟩ rfl⟩
    · contradiction

#print axioms first_index
#print axioms index_first
#print axioms first_neighbors

end Andreev.Direct
