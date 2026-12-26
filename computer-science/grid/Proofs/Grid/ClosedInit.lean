import Grid.ClosedCounted

/-! Bootstrapping the fixed work slots. The number of slots and the
capacity multiplier are constants of the closed program. -/
namespace Grid.Closed
open Code CircuitRun CircuitTape
namespace Macro

def commands {r : ℕ} : List (Code r) → Code r
  | [] => .skip
  | a::t => a ≫ₛ commands t

def frame (measure : Fin r) (scale : ℕ) (slots : List (Fin r)) : Code r :=
  commands (slots.map (fun j => allocate measure j scale))

def prepare (measure : Fin r) (scale : ℕ) : Code r :=
  lengthPlusTwo measure ≫ₛ frame measure scale ((List.finRange r).filter (· ≠ measure))

def withFrame (measure : Fin r) (scale : ℕ) (p : Code r) : Code r := prepare measure scale ≫ₛ p

def frameStore (s : Store r) (bits : List Bool) (scale : ℕ) (slots : List (Fin r)) : Store r :=
  ⟨s.source,fun i => if i ∈ slots then Tape.start (List.replicate (bits.length*scale) false) else s.work i⟩

theorem frameStore_cons (s : Store r) (bits : List Bool) (scale : ℕ) (j : Fin r) (slots : List (Fin r)) :
    frameStore (s.setHead (.work j) (Tape.start (List.replicate (bits.length*scale) false))) bits scale slots =
      frameStore s bits scale (j::slots) := by
  cases s
  unfold frameStore Store.setHead Store.replace
  congr 1
  funext i
  by_cases he : i = j
  · subst i; by_cases ht : j ∈ slots <;> simp [ht]
  · by_cases ht : i ∈ slots <;> simp [he,ht]

theorem frame_eval (s : Store r) (i : Fin r) (scale : ℕ) (bits : List Bool) (slots : List (Fin r))
    (count : AtWord s i bits) (hs : slots.Nodup) (hi : i ∉ slots)
    (hz : ∀ j ∈ slots, AtWord s j []) : Eval (frame i scale slots) s [] (frameStore s bits scale slots) := by
  induction slots generalizing s with
  | nil => exact .skip _
  | cons j slots ih =>
    rw [List.nodup_cons] at hs
    have hj : i ≠ j := fun e => hi (e ▸ List.mem_cons_self _ _)
    have he := allocate_eval s hj scale bits
    rw [setWord_eq count,setWord_eq (hz j (List.mem_cons_self _ _))] at he
    let v := s.setHead (.work j) (Tape.start (List.replicate (bits.length*scale) false))
    have hv : AtWord v i bits := by simpa [AtWord,v,Store.setHead,Store.work_replace_other _ _ _ _ hj] using count
    have hv' : ∀ k ∈ slots, AtWord v k [] := by
      intro k hk
      have hd : k ≠ j := fun h => hs.1 (h ▸ hk)
      simpa only [AtWord,v,Store.setHead,Store.work_replace_other _ _ _ _ hd] using hz k (List.mem_cons_of_mem _ hk)
    have ht := ih v hv hs.2 (fun p => hi (List.mem_cons_of_mem _ p)) hv'
    rw [show frameStore v bits scale slots = frameStore s bits scale (j::slots) from frameStore_cons ..] at ht
    exact he.seq ht

def initialStore (i : Fin r) (scale : ℕ) (input : List Bool) : Store r :=
  let bits := countInput input [false,true]
  frameStore ((Store.start r input).setHead (.work i) (Tape.start bits)) bits scale
    ((List.finRange r).filter (· ≠ i))

theorem prepare_eval (i : Fin r) (scale : ℕ) (input : List Bool) :
    Eval (prepare i scale) (Store.start r input) [] (initialStore i scale input) := by
  let bits := countInput input [false,true]
  let v₀ := (Store.start r input).setHead (.work i) (Tape.start bits)
  let slots := (List.finRange r).filter (· ≠ i)
  have hlo : AtWord v₀ i bits := Store.work_setHead_work ..
  have hn : slots.Nodup := (List.nodup_finRange _).filter _
  have hno : i ∉ slots := by
    intro hm
    exact (of_decide_eq_true (List.mem_filter.mp hm).2) rfl
  have hw : ∀ j ∈ slots, AtWord v₀ j [] := by
    intro j hj
    have hj' : j ≠ i := of_decide_eq_true (List.mem_filter.mp hj).2
    simp [AtWord,v₀,Store.setHead,Store.work_replace_other _ _ _ _ hj',Store.start]
  exact (lengthPlusTwo_eval i input).seq (frame_eval v₀ i scale bits slots hlo hn hno hw)

theorem init_eval (i : Fin r) (scale : ℕ) (input : List Bool) (p : Code r)
    {out : List Bool} {v : Store r} (h : Eval p (initialStore i scale input) out v) :
    Eval (withFrame i scale p) (Store.start r input) out v := by
  simpa only [withFrame,List.nil_append] using (prepare_eval i scale input).seq h

theorem initialStore_bound (i : Fin r) (scale : ℕ) (input : List Bool) (j : Fin r) :
    ((initialStore i scale input).work j).size ≤ max 1 scale * (input.length+2).size := by
  obtain ⟨_,_,h⟩ := lengthPlusTwo_value i input
  unfold initialStore frameStore
  dsimp only
  split
  · simp only [Tape.start_size,List.length_replicate]
    rw [Nat.mul_comm (countInput input [false,true]).length]
    have hb : (countInput input [false,true]).length ≤ (input.length+2).size := by
      simpa [countInput_spec,littleValue,Nat.add_comm] using countInput_fits input [false,true] (by decide)
    exact Nat.mul_le_mul (le_max_right ..) hb
  · exact (h j).trans (by simpa using Nat.mul_le_mul_right (input.length+2).size (le_max_left 1 scale))

theorem withFrame_prefix (i : Fin r) (scale : ℕ) (input : List Bool) (p : Code r) (hp : p.noExtend = true)
    {out : List Bool} {t : Store r} (ht : Eval p (initialStore i scale input) out t)
    {seen : List Bool} {u : State r} (hu : (withFrame i scale p).compile.Path ⟨0,Store.start r input⟩ seen u) :
    Machine.cells u.store ≤ r*(max 1 scale*(input.length+2).size+1) := by
  have he := (init_eval i scale input p ht).compiled
  exact Machine.uniform_prefix he (List.get?_eq_none.mpr (by simp [Code.compile])) hu
    (fun j => (ht.size hp j).le.trans (initialStore_bound i scale input j))

end Macro
end Grid.Closed
