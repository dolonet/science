import Grid.GreedyRunVirtual

/-! Read-only zipper semantics for the finite guarded cursor. -/
namespace Grid.GreedyRun.Virtual
open ApproxRun

def observe (h : Head) : ℤ → Mark
  | .ofNat 0 => h.cell
  | .ofNat (k+1) => (h.right.get? k).getD .blank
  | .negSucc k => (h.left.get? k).getD .blank

private theorem headD_get (bits : List Mark) : bits.headD .blank = (bits.get? 0).getD .blank := by
  cases bits <;> rfl

private theorem tail_get (bits : List Mark) (k : ℕ) : bits.tail.get? k = bits.get? (k+1) := by
  cases bits <;> rfl

theorem observe_move (h : Head) (i : ℤ) (mv : Move) :
    observe (h.move mv) i = observe h (i+offset mv) := by
  cases mv with
  | stay => simp [offset,Head.move]
  | left =>
    cases i with
    | ofNat i =>
      rcases i with _|(_|i)
      · simpa only [Head.move,observe,offset] using headD_get h.left
      · rfl
      · have h : ((i+1+1:ℕ):ℤ)+offset .left = ((i+1:ℕ):ℤ) := by simp [offset]
        rw [Int.ofNat_eq_coe,h]
        rfl
    | negSucc i =>
      have h' : Int.negSucc i+offset .left = Int.negSucc (i+1) := by simp [offset,Int.negSucc_eq]; omega
      rw [h']
      exact congrArg (·.getD .blank) (tail_get h.left i)
  | right =>
    cases i with
    | ofNat i =>
      cases i with
      | zero => simpa only [Head.move,observe,offset] using headD_get h.right
      | succ i =>
        have h' : ((i+1:ℕ):ℤ)+offset .right = ((i+1+1:ℕ):ℤ) := by simp [offset]
        rw [Int.ofNat_eq_coe,h']
        exact congrArg (·.getD .blank) (tail_get h.right i)
    | negSucc i =>
      cases i with
      | zero => rfl
      | succ i =>
        have h' : Int.negSucc (i+1)+offset .right = Int.negSucc i := by simp [offset,Int.negSucc_eq]
        rw [h']
        rfl

def View (bits : List Bool) (p : ℤ) (h : Head) : Prop :=
  ∀ r, observe h r = readAt bits (p+r)

theorem View.current {bits p h} (hv : View bits p h) : h.cell = readAt bits p := by
  simpa only [observe,Int.add_zero] using hv 0

theorem View.move {bits p h} (hv : View bits p h) (mv : Move) : View bits (p+offset mv) (h.move mv) := by
  intro r
  rw [observe_move,hv]
  congr 1
  omega

theorem View.initial (bits : List Bool) : View bits 0 (Head.readInput bits) := by
  rcases bits with _|⟨b,bs⟩ <;> intro i <;> cases i with
  | ofNat n =>
    cases n with
    | zero => simp [Head.readInput,observe,readAt,Mark.bit,List.get?_map,Option.getD]
    | succ n =>
      have hn : ¬ (n : ℤ)+1 < 0 := by omega
      simp [Head.readInput,observe,readAt,Mark.bit,List.get?_map,Option.getD,hn]
  | negSucc n =>
    have h : Int.negSucc n < 0 := Int.negSucc_lt_zero n
    simp [Head.readInput,observe,readAt,h]

private theorem pairs_index (bits : List Bool) (i : ℕ) (h : i < 2*bits.length) :
    (pairs bits).get? i = if i%2 = 1 then bits.get? (i/2) else some false := by
  induction bits generalizing i with
  | nil => simp at h
  | cons b bs ih =>
    rcases i with _|(_|i)
    · rfl
    · rfl
    · have hlt : i < 2*bs.length := by simp only [List.length_cons] at h; omega
      have hm : (i+1+1)%2 = i%2 := by omega
      have hd : (i+1+1)/2 = (i/2)+1 := by omega
      simp only [pairs,List.get?_cons_succ,ih i hlt,hm,hd]

private theorem negative_cast (v : ℤ) (hv : ¬ v < 0) : (v.toNat : ℤ) = v :=
  Int.toNat_of_nonneg (le_of_not_gt hv)

theorem mark_correct (bits : List Bool) {z v p} (h : invariant bits.length z v p) :
    mark z (readAt bits p) = readAt (guardBits bits) v := by
  cases z with
  | before =>
    have hv : v < 0 := h.1
    simp [mark,readAt,hv]
  | after =>
    have hv : ¬ v < 0 := by simp [invariant] at h; omega
    have hc := negative_cast v hv
    have hl : (guardBits bits).length ≤ v.toNat := by
      rw [guardBits_length]
      simp [invariant] at h
      omega
    simp [mark,readAt,hv,List.get?_eq_none.mpr hl]
  | lowEven | lowOdd =>
    have hv : ¬ v < 0 := by simp [invariant] at h; omega
    have hc := negative_cast v hv
    have hl : v.toNat < (List.replicate (2*bits.length) false).length := by
      rw [List.length_replicate]
      simp [invariant] at h
      omega
    simp only [mark,readAt,if_neg hv,guardBits,List.get?_append hl,List.get?_eq_get hl,
      List.get_replicate]
    rfl
  | highEven | highOdd =>
    have hv : ¬ v < 0 := by simp [invariant] at h; omega
    have hc := negative_cast v hv
    have ha : (List.replicate (2*bits.length) false).length ≤ v.toNat := by
      rw [List.length_replicate]
      simp [invariant] at h
      omega
    have hl : v.toNat-2*bits.length < 2*bits.length := by simp [invariant] at h; omega
    have hp : ¬ p < 0 := by simp [invariant] at h; omega
    have hd := negative_cast p hp
    have he : (v.toNat-2*bits.length)/2 = p.toNat := by simp [invariant] at h; omega
    have hcW : 2*bits.length ≤ v.toNat := by simpa using ha
    have hm : (v.toNat-2*bits.length)%2 = v.toNat%2 := by omega
    simp only [readAt,if_neg hv,if_neg hp,guardBits,List.get?_append_right ha,List.length_replicate,
      pairs_index _ _ hl,he,hm]
    first
    | have hp : ¬ v.toNat%2 = 1 := by simp [invariant] at h; omega
      simp [hp,mark,Mark.bit]
    | have hp : v.toNat%2 = 1 := by simp [invariant] at h; omega
      simp [hp,mark]

end Grid.GreedyRun.Virtual
