import Grid.ClosedPrintBook

/-! One replay event either increments the count or emits the
corresponding BookTape rows. Both operations preserve the live
graph/circuit fields outside their designated output registers. -/
namespace Grid.Closed.Graph
open Register Complexity.Stream CircuitTape

def rawRows (k n : ℕ) (rs : List Record) : List Bool :=
  BookTape.rowTape k ((rs.bind rawRecord).map (RowBridge.row n))

def rowCount (rs : List Record) := (rs.bind rawRecord).length

def sendRows (printing : Bool) (k n : ℕ) (rs : List Record) : List Bool :=
  if printing then rawRows k n rs else []

def sendCount (printing : Bool) (rs : List Record) := if printing then 0 else rowCount rs

def deliverySaved (j : Slot) : Prop := PrintKeep 0 j ∧ j ≠ 54 ∧ j ≠ 50

theorem deliver_changes (input : Grid.Closed.Tape) (w k n : ℕ) (v : Values 96) (hv : Fits v w)
    (printing : Bool) (f : DataSlots) (hf : IsPrintData f) (t : Tag) (R : Grid.Complexity.Stream.File)
    (hR : v ∘ f = R)
    (hP : printing = true → k ≤ w ∧ n ≤ 2^w ∧ 4 ≤ 2^w ∧ v 56 = 2^k-1 ∧
      ∀ b ∈ code t, ∀ e ∈ b.pos ++ b.neg, e.eval R < n)
    (hC : printing = false → v 50+rowCount [(t,R)] < 2^w) :
    ∃ z, Fits z w ∧ z 50 = v 50+sendCount printing [(t,R)] ∧
      (∀ j, deliverySaved j → z j = v j) ∧
      Changes (deliver printing t f) input w v (sendRows printing k n [(t,R)]) z := by
  cases printing
  · have hc := hC rfl
    have H := Print.recordCount_changes input w v hv 50 t (by simpa [rowCount,rawRecord] using hc)
    refine ⟨_,updates_fit hv 50 _ (by simpa [rowCount,rawRecord] using hc),?_,?_,H⟩
    · simp [sendCount,rowCount,rawRecord]
    · intro j hj
      simp [hj.2.2]
  · obtain ⟨hk,hn,h4,hm,hl⟩ := hP rfl
    obtain ⟨z,hz,hzK,hzE⟩ := record_changes input w k hk f hf (code t) v hv hm
      (by rw [hR]; exact shape_safe t R n w hn h4 hl)
    rw [hR,records_fields_eq n k R _ hl] at hzE
    refine ⟨z,hz,?_,fun j hj => hzK j hj.1 hj.2.1,?_⟩
    · simpa [sendCount] using hzK 50 (Or.inl (by decide)) (by decide)
    · simpa [deliver,Print.record,sendRows,rawRows,rawRecord] using hzE

end Grid.Closed.Graph
