import Grid.RowTransferInput

/-! The header, cell directory and signed reference sequence agree
bit for bit with a Book input to the recognition programs. -/
namespace Grid.RowTransfer
open Finset Complexity.Row Complexity.Stream
open BudgetVerify (rowEmbedding)
open Succinct
open Isolation (Term)
variable {n B : ℕ}

open BookTape (RawRow bookTape bookRows)
open Physical Scan
open SuccinctCost (Raw Listing)
variable {rs : List (RawRow n)}

def listed (h : Sized B rs) (hn : 0 < n) (hb : n ≤ B) (hr : rs.length ≤ B) :
    Tape (screen (side n)) (printed h) where
  listing := by
    refine ⟨by simpa using hn.trans_le hb,by rwa [screen_card],by rwa [printed_length],?_⟩
    intro t ht
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp ht
    constructor <;> intro x hx <;>
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx <;> exact inside j
  cell := numbered
  complete := complete n

def castRow {m : ℕ} (e : n = m) (t : RawRow n) : RawRow m :=
  (t.1.map (Fin.cast e),t.2.map (Fin.cast e))

theorem cast_tape {m : ℕ} (e : n = m) (rs : List (RawRow n)) (B : ℕ) :
    BookTape.tape B m column (rs.map (castRow e)) = BookTape.tape B n column rs := by
  subst m
  have he (t : RawRow n) : castRow rfl t = t := by
    have hh : Fin.cast (rfl : n = n) = id := rfl
    simp [castRow,hh]
  rw [show castRow (rfl : n = n) = id from funext he,List.map_id]

def directory (h : Sized B rs) (hn : 0 < n) (hb : n ≤ B) (hr : rs.length ≤ B) :
    Book (listed h hn hb hr) where
  row i s :=
    let t := castRow (screen_card n).symm (rs.get (i.cast (printed_length h)))
    match s with | .pos => t.1 | .neg => t.2
  correct i s := by
    rw [printed_record]
    cases s <;> simp only [castRow,List.map_map] <;> rfl

theorem rows_recorded (h : Sized B rs) (hn : 0 < n) (hb : n ≤ B) (hr : rs.length ≤ B) :
    bookRows (directory h hn hb hr) = rs.map (castRow (screen_card n).symm) := by
  apply List.ext_get
  · rw [BookTape.bookRows_length,printed_length,List.length_map]
  · intro j hj hk
    simp only [bookRows,directory,List.get_ofFn,List.get_map]
    rfl

theorem recording (h : Sized B rs) (hn : 0 < n) (hb : n ≤ B) (hr : rs.length ≤ B) :
    bookTape (directory h hn hb hr) = BookTape.tape B n column rs := by
  rw [bookTape,rows_recorded]
  exact cast_tape (screen_card n).symm rs B

def asPort (h : Sized B rs) (hn : 0 < n) (hb : n ≤ B) (hr : rs.length ≤ B) :
    Wire.Port (directory h hn hb hr) :=
  ⟨BookTape.tape B n column rs,(recording h hn hb hr).symm⟩

end Grid.RowTransfer
