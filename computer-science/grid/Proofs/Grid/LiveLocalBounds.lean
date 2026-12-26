import Grid.LiveLocal

/-! Local request, witness and propagation bounds. A choice advances
the external witness head by at most one fixed block and a request
consumes one fixed frame, counting its padding. -/
namespace Grid.Physical.Live
open Succinct SuccinctCost Scan Wire Dispatch Fetch SignedHorn
open Grid.ScanDigits (Cursor)
variable {d B : ℕ} {n : Fin d → ℤ}
variable {X : Finset (Point (Fin d))} {l : List (Raw (Fin d) B)}
variable {D : Tape X l} {F : Book D}

def witnessCap (M : ℕ) := (2*M+4)*(4*M+3)

theorem word_bits_positive (M : ℕ) : 0 < bitsPerWord M :=
  Nat.size_pos.mpr (by omega)

theorem choice_span_bound (P : Port F) : span X ≤ 2*P.bits.length+4 := by
  have hc := D.listing.cells.trans (P.valid.symm ▸ BookTape.bookTape_bound F)
  have hw : (2*X.card+2).size ≤ 2*X.card+2 := Nat.size_le.mpr (Nat.lt_two_pow _)
  unfold span digits
  omega

theorem request_span_bound (P : Port F) (b : Engine) : requestSpan X b ≤ witnessCap P.bits.length := by
  have hc := D.listing.cells.trans (P.valid.symm ▸ BookTape.bookTape_bound F)
  have hspan := choice_span_bound P
  cases b with
  | plain | horn _ => exact Nat.zero_le _
  | path =>
    exact Nat.mul_le_mul hspan (by omega)
  | counterexample =>
    apply hc.trans
    unfold witnessCap
    exact (by omega : P.bits.length ≤ 2*P.bits.length+4).trans
      (Nat.le_mul_of_pos_right _ (by omega))

theorem witnessCap_fits (M : ℕ) : witnessCap M < 2 ^ (2*bitsPerWord M) := by
  let W := 2^bitsPerWord M
  have hM : 4*M+7 < W := Nat.lt_size_self _
  have h₁ : 2*M+4 < W := (by omega : 2*M+4 ≤ 4*M+7).trans_lt hM
  have h₂ : 4*M+3 ≤ W := (by omega : 4*M+3 ≤ 4*M+7).trans hM.le
  calc
    _ < W*W := Nat.mul_lt_mul_of_lt_of_le h₁ h₂ (by omega)
    _ = _ := by
      change 2^bitsPerWord M * 2^bitsPerWord M = _
      rw [← pow_add,two_mul]

theorem request_counter_bound (P : Port F) (r : State X l) (f : Family) (b : Engine)
    (c : Cursor) :
    let a := requestWithHead P r f b c
    a.reads ≤ jobCap P.bits.length ∧
      a.value.2.position-c.position ≤ witnessCap P.bits.length := by
  have h := requestWithHead_exact P r f b c
  dsimp only at h ⊢
  rw [h.2.1,h.2.2,Nat.add_sub_cancel_left]
  exact ⟨(request_spec P r f b c.unread).2,(min_le_left ..).trans (request_span_bound P b)⟩

theorem walk_counter_bound (P : Port F) (r : State X l) (f : Family) (j : ℕ)
    (v : WalkRegisters X) (c : Cursor)
    (hj : j ≤ 2*(Fetch.limit P r f).val+3) :
    let a := walkForward P r f (Fetch.limit P r f) j v c (X.card+1)
    a.reads ≤ 5*P.bits.length+4 ∧ a.value.2.position-c.position ≤ witnessCap P.bits.length := by
  have hc := D.listing.cells.trans (P.valid.symm ▸ BookTape.bookTape_bound F)
  have he := walkForward_exact P r f (Fetch.limit P r f) j v c (X.card+1)
  have hm : j ≤ 4*X.card+3 := by omega
  dsimp only
  rw [he.1,he.2,(Cursor.skip_spec _ _).2,Nat.add_sub_cancel_left]
  exact ⟨by omega,(min_le_left ..).trans (Nat.mul_le_mul (choice_span_bound P) (by omega))⟩

theorem vectorRounds_reads (P : Port F) (r : State X l) (f : Family) (k : Kind)
    (j : ℕ) (v : Meter (Vec X)) :
    (vectorRounds P r f k j v).reads = v.reads+j*X.card := by
  induction j generalizing v with
  | zero => simp [vectorRounds]
  | succ j ih =>
    rw [vectorRounds,ih]
    simp only [vectorStep,Nat.succ_mul]
    omega

theorem vector_counter_bound (P : Port F) (r : State X l) (f : Family) (k : Kind)
    (j : ℕ) (hj : j ≤ (Fetch.limit P r f).val/2) :
    (vectorRun P r f k j).reads ≤ P.bits.length*P.bits.length := by
  have hc := D.listing.cells.trans (P.valid.symm ▸ BookTape.bookTape_bound F)
  rw [vectorRun,vectorRounds_reads,zero_add]
  exact Nat.mul_le_mul (by omega) hc

theorem stored_vector_read (P : Port F) (v : Vec X) (j : Fin X.card) :
    (peek v.val j.val).1 = atBit (X := X) v j ∧
    (peek v.val j.val).2 ≤ 2*P.bits.length := by
  have hc := D.listing.cells.trans (P.valid.symm ▸ BookTape.bookTape_bound F)
  have he := peek_moves v.val j.val
  rw [v.property] at he
  exact ⟨vectorBit_eq v j, he.trans (Nat.mul_le_mul_left _ hc)⟩

theorem stored_image_read (P : Port F) (s : Cursor) (j : Fin X.card) :
    let im := (prefixRead X.card s []).1
    im.length ≤ P.bits.length ∧
    (peek im j.val).1 = (im.get? j.val).getD false ∧ (peek im j.val).2 ≤ 2*P.bits.length := by
  have hc := D.listing.cells.trans (P.valid.symm ▸ BookTape.bookTape_bound F)
  have h : (prefixRead X.card s []).1.length ≤ P.bits.length := by
    rw [prefixRead_exact,List.reverse_nil,List.nil_append,List.length_take]
    exact (min_le_left ..).trans hc
  exact ⟨h,peek_val _ _,(peek_moves _ _).trans (Nat.mul_le_mul_left _ h)⟩

end Grid.Physical.Live
