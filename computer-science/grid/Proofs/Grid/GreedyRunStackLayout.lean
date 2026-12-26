import Grid.GreedyRunStacks

/-! Stack entries are packed bottom first in parallel columns. A
stack operation changes a single addressed column, and leaves each
other track's projection unchanged. -/
namespace Grid.GreedyRun.Stacks
open ApproxRun Control
variable {α : Type} {k : ℕ}

def startTape (p : ℤ) : Cell α k := if p = 0 then anchor else vacant

theorem packed_empty : Packed (fun _ : Fin k => ([] : List α)) startTape := by
  refine ⟨by simp [startTape],fun j => ?_⟩
  have hj : (j:ℤ)+1 ≠ 0 := by omega
  simp [startTape,hj,vacant,anchor,slot]

def setTrack (f : ℤ → Cell α k) (p : ℤ) (i : Fin k) (x : Option α) :=
  assign f p (edit (f p) i x)

theorem packed_update {stacks : Fin k → List α} {f : ℤ → Cell α k}
    (H : Packed stacks f) (i : Fin k) (d : ℕ) (new : List α) (x : Option α)
    (h : ∀ q : ℕ, new.reverse.get? q = if q = d then x else (stacks i).reverse.get? q) :
    Packed (Function.update stacks i new) (setTrack f ((d:ℤ)+1) i x) := by
  refine ⟨?_ ,fun j => ⟨?_,fun u => ?_⟩⟩
  · have hd : (0:ℤ) ≠ (d:ℤ)+1 := by omega
    simp [setTrack,assign,hd,H.1]
  · by_cases hj : j = d
    · subst j; simp [setTrack,edit,anchor]
    · have he : (j:ℤ)+1 ≠ (d:ℤ)+1 := by omega
      simpa only [setTrack,assign,if_neg he] using (H.2 j).1
  · by_cases hj : j = d
    · subst j
      by_cases hu : u = i
      · subst u
        simp [setTrack,h]
      · simpa only [setTrack,assign_same,slot_edit_other _ _ _ _ hu,Function.update_noteq hu] using (H.2 d).2 u
    · have he : (j:ℤ)+1 ≠ (d:ℤ)+1 := by omega
      by_cases hu : u = i
      · subst u
        simpa only [setTrack,assign,if_neg he,Function.update_same,h,if_neg hj] using (H.2 j).2 i
      · simpa only [setTrack,assign,if_neg he,Function.update_noteq hu] using (H.2 j).2 u

private theorem append_get? (l : List α) (x : α) (j : ℕ) :
    (l++[x]).get? j = if j = l.length then some x else l.get? j := by
  by_cases h : j < l.length
  · rw [List.get?_append h,if_neg (Nat.ne_of_lt h)]
  · have hh : l.length ≤ j := by omega
    rw [List.get?_append_right hh,List.get?_eq_none.mpr hh]
    rcases lt_or_eq_of_le hh with hj|rfl
    · have he : [x].length ≤ j-l.length := by simp; omega
      simp [List.get?_eq_none.mpr he,Nat.ne_of_gt hj]
    · simp

theorem packed_push {stacks : Fin k → List α} {f : ℤ → Cell α k}
    (H : Packed stacks f) (i : Fin k) (x : α) :
    Packed (Function.update stacks i (x::stacks i))
      (setTrack f (((stacks i).length:ℤ)+1) i (some x)) := by
  apply packed_update H
  intro j
  simpa only [List.reverse_cons,List.length_reverse] using append_get? (stacks i).reverse x j

theorem packed_pop {stacks : Fin k → List α} {f : ℤ → Cell α k}
    (H : Packed stacks f) (i : Fin k) (x : α) (xs : List α) (Hs : stacks i = x::xs) :
    Packed (Function.update stacks i xs) (setTrack f ((xs.length:ℤ)+1) i none) := by
  apply packed_update H
  intro j
  rw [Hs,List.reverse_cons,append_get?,List.length_reverse]
  by_cases h : j = xs.length
  · rw [if_pos h]
    exact List.get?_eq_none.mpr (by rw [h,List.length_reverse])
  · simp [h]

theorem Packed.present {stack : Fin k → List α} {f : ℤ → Cell α k}
    (H : Packed stack f) (i : Fin k) (j : ℕ) (h : j < (stack i).length) :
    (slot (f ((j:ℤ)+1)) i).isSome = true := by
  have hj : j < (stack i).reverse.length := by simpa using h
  rw [(H.2 j).2 i,List.get?_eq_get hj]
  rfl

theorem Packed.tip {stack : Fin k → List α} {f : ℤ → Cell α k}
    (H : Packed stack f) (i : Fin k) : slot (f (((stack i).length:ℤ)+1)) i = none := by
  rw [(H.2 ((stack i).length)).2 i,List.get?_eq_none]
  simp

theorem Packed.top {stack : Fin k → List α} {f : ℤ → Cell α k}
    (H : Packed stack f) (i : Fin k) (x : α) (xs : List α) (Hs : stack i = x::xs) :
    slot (f ((xs.length:ℤ)+1)) i = some x := by
  rw [(H.2 xs.length).2 i,Hs,List.reverse_cons,append_get?,List.length_reverse,if_pos rfl]

end Grid.GreedyRun.Stacks
