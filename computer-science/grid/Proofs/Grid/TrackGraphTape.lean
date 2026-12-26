import Grid.TrackGraphMachine

/-! Read and write laws for the product work tape. The logical head
positions are represented by unique marker bits in each track. -/
namespace Grid.TrackGraph

open Closed
open LogGraph (headStep inputSymbol)

abbrev position (t : Tape) := t.left.length

def atHead (t : Tape) : Seen := (decide (position t = 0),t.bits.get? (position t))

@[simp] theorem position_le (t : Tape) : position t ≤ t.size := Nat.le_add_right ..

theorem atHead_exact (t : Tape) : showSymbol (atHead t) = t.symbol := by
  have h : t.bits.get? (position t) = t.right.head? := by
    rw [Tape.bits,List.get?_append_right (by simp),List.length_reverse,Nat.sub_self]
    cases t.right <;> rfl
  rw [atHead,h,Tape.symbol]
  obtain ⟨l,r⟩ := t
  cases l <;> cases r <;> rfl

theorem left_position (t : Tape) (h : goes t.symbol .left = true) :
    position t.leftStep + 1 = position t := by
  obtain ⟨l,r⟩ := t
  cases l with
  | nil => simp [goes,Tape.symbol_first,Tape.first] at h
  | cons b l => rfl

theorem right_position (t : Tape) (h : goes t.symbol .right = true) :
    position t.rightStep = position t + 1 := by
  obtain ⟨l,r⟩ := t
  cases r with
  | nil => simp [goes,Tape.symbol_endmark,Tape.endmark] at h
  | cons b r => rfl

theorem stopped (t : Tape) (d : Side) (h : goes t.symbol d = false) : d.move t = t := by
  obtain ⟨l,r⟩ := t
  cases d <;> cases l <;> cases r <;>
    simp_all [goes,Tape.first,Tape.endmark,Side.move,Tape.leftStep,Tape.rightStep]

theorem write_position (t : Tape) (b : Bool) : position (t.extend.put b) = position t := by
  obtain ⟨l,r⟩ := t
  cases r <;> rfl

theorem write_digit (t : Tape) (b : Bool) (j : ℕ) :
    (t.extend.put b).bits.get? j = if j = position t then some b else t.bits.get? j := by
  obtain ⟨l,r⟩ := t
  have H (s : List Bool) : (l.reverse ++ s).get? j =
      if j < l.length then l.reverse.get? j else s.get? (j-l.length) := by
    split
    · rename_i h; exact List.get?_append (by simpa using h)
    · rename_i h; simpa using List.get?_append_right (l₁:=l.reverse) (l₂:=s) (by simp; omega)
  cases r <;> simp only [Tape.extend,Tape.put,Tape.bits,position,H]
  all_goals
    by_cases h : j < l.length
    · simp [h,ne_of_lt h]
    · by_cases he : j = l.length
      · simp [h,he]
      · rw [if_neg h,if_neg h,if_neg he]
        have e : j-l.length = (j-l.length-1)+1 := by omega
        rw [e]
        rfl

variable {r n W : ℕ}

def packed (s : Store r) (j : Fin W) : Letter r :=
  (decide (j.val = 0),fun i => (s.work i).bits.get? j.val,
    fun i => decide (j.val = position (s.work i)))

@[simp] theorem packed_first (s : Store r) (j : Fin W) : (packed s j).1 = decide (j.val = 0) := rfl

@[simp] theorem packed_mark (s : Store r) (j : Fin W) (i : Fin r) :
    (packed s j).2.2 i = decide (j.val = position (s.work i)) := rfl

theorem packed_start (x : List Bool) (j : Fin W) :
    packed (Store.start r x) j =
      if j.val = 0 then Letter.first else Letter.blank := by
  by_cases h : j.val = 0 <;> simp [packed,Store.start,Tape.start,Tape.bits,position,h,Letter.first,Letter.blank]

theorem input_preview (x : List Bool) (t : Tape) (j : Fin (x.length+2))
    (h : j.val = position t) : decide (inputSymbol x.get j = .left) = (atHead t).1 := by
  unfold atHead inputSymbol
  by_cases H : j.val = 0
  · simp [H,← h]
  · rw [dif_neg H]
    have hp : position t ≠ 0 := h ▸ H
    simp only [hp,decide_False]
    split
    · decide
    · split <;> decide

theorem input_visible (x : List Bool) (t : Tape) (ht : t.bits = x) (j : Fin (x.length+2))
    (h : j.val = position t + 1) : see (atHead t).1 (inputSymbol x.get j) = atHead t := by
  obtain ⟨l,r⟩ := t
  subst x
  have hlen : (Tape.bits ⟨l,r⟩).length = l.length+r.length := (Tape.size_bits _)
  change j.val = l.length+1 at h
  have hd : (Tape.bits ⟨l,r⟩).get? l.length = r.head? := by
    rw [Tape.bits,List.get?_append_right (by simp),List.length_reverse,Nat.sub_self]
    cases r <;> rfl
  unfold inputSymbol atHead
  rw [dif_neg (show j.val ≠ 0 by omega)]
  simp only [position,hd]
  by_cases H : j.val = (Tape.bits ⟨l,r⟩).length+1
  · rw [dif_pos H]
    have he : r.length = 0 := by omega
    obtain rfl := List.length_eq_zero.mp he
    rfl
  · rw [dif_neg H]
    cases r with
    | nil =>
      have he : (Tape.bits ⟨l,[]⟩).length = l.length := by simp [Tape.bits]
      exact (H (by omega)).elim
    | cons b z =>
      have hb : (Tape.bits ⟨l,b::z⟩).get? (j.val-1) = some b := by
        simpa [show j.val-1 = l.length by omega] using hd
      have hh := List.get?_eq_get (l:=Tape.bits ⟨l,b::z⟩) (n:=j.val-1) (by omega)
      rw [hb] at hh
      have hv := Option.some.inj hh
      rw [← hv]
      cases b <;> rfl

end Grid.TrackGraph
