import Grid.StaticMemoryPath

/-! Horn propagation retains one completed vector while it constructs
the replacement from the last cell backwards. The counterexample
mode copies one image block. Other modes never allocate an assignment. -/
namespace Grid.Physical.Static.Memory
open Scan Direct Run Charge SignedHorn
open Dispatch (bitsPerWord)
open Grid.Physical.Live (probeWidth bound_fits)

variable {d B m t : ℕ}

def hornPartial {m : ℕ} (get : Direct.Job m → Bool) (k : Kind) (r : ℕ) (i : ℕ) :
    Direct.Vector m × List Bool :=
  let old := callRounds get k r (initialCallVector m)
  (old,(nextCallVector get k old).val.drop i)

theorem hornPartial_completed {m : ℕ} (get : Direct.Job m → Bool) (k : Kind) (r : ℕ) :
    (hornPartial get k r 0).2 = (nextCallVector get k (hornPartial get k r 0).1).val := rfl

private theorem drop_cons_get {α : Type} (ls : List α) (i : ℕ) (h : i < ls.length) :
    ls.drop i = ls.get ⟨i,h⟩ :: ls.drop (i+1) := by
  induction i generalizing ls with
  | zero => cases ls with
    | nil => exact False.elim (Nat.not_lt_zero _ h)
    | cons a t => rfl
  | succ i ih => cases ls with
    | nil => exact False.elim (Nat.not_lt_zero _ h)
    | cons a t => exact ih t (Nat.lt_of_succ_lt_succ h)

theorem hornPartial_progress {m : ℕ} (get : Direct.Job m → Bool) (k : Kind) (r i : ℕ) (hi : i < m) :
    (hornPartial get k r i).2 =
      get (.propagate k (hornPartial get k r (i+1)).1 ⟨i,hi⟩) :: (hornPartial get k r (i+1)).2 := by
  let old := callRounds get k r (initialCallVector m)
  let next := nextCallVector get k old
  have hidx : i < next.val.length := by rwa [next.property]
  change next.val.drop i = get (.propagate k old ⟨i,hi⟩) :: next.val.drop (i+1)
  rw [drop_cons_get next.val i hidx]
  congr 1
  have H : next.val.get? i = some (get (.propagate k old ⟨i,hi⟩)) := by
    change (callVector (fun j => get (.propagate k old j))).val.get? i = _
    rw [callVector_eq]
    rw [List.get?_eq_get (h := (List.length_ofFn _).symm ▸ hi),List.get_ofFn]
    rfl
  rw [List.get?_eq_get (h := hidx)] at H
  exact Option.some.inj H

theorem hornPartial_length {m : ℕ} (get : Direct.Job m → Bool) (k : Kind) (r i : ℕ) :
    (hornPartial get k r i).1.val.length+(hornPartial get k r i).2.length = m+(m-i) := by
  simp only [hornPartial,List.length_drop,(callRounds get k r (initialCallVector m)).property,
    (nextCallVector get k (callRounds get k r (initialCallVector m))).property]

theorem hornPartial_capacity {m M : ℕ} (get : Direct.Job m → Bool) (k : Kind) (r i : ℕ) (hm : m ≤ M) :
    (hornPartial get k r i).1.val.length+(hornPartial get k r i).2.length ≤ 2*M := by
  rw [hornPartial_length]
  omega

def imagePrefix (m : ℕ) (w : List Bool) (j : ℕ) := w.take (min j m)

theorem imagePrefix_end (m : ℕ) (w : List Bool) : imagePrefix m w m = w.take m := by
  simp [imagePrefix]

theorem imagePrefix_capacity (m M : ℕ) (w : List Bool) (j : ℕ) (hm : m ≤ M) :
    (imagePrefix m w j).length ≤ M := by
  rw [imagePrefix,List.length_take]
  exact (min_le_left ..).trans ((min_le_right ..).trans hm)

def buffers (m : ℕ) (get : Direct.Job m → Bool) (b : Engine) (s : List Bool) (r i : ℕ) : List Bool :=
  match b with
  | .plain | .path => []
  | .counterexample => imagePrefix m s i
  | .horn k => (hornPartial get k r i).1.val ++ (hornPartial get k r i).2

theorem buffers_bound (m M : ℕ) (get : Direct.Job m → Bool) (b : Engine) (s : List Bool) (r i : ℕ)
    (hm : m ≤ M) : (buffers m get b s r i).length ≤ Fetch.auxiliary M b := by
  cases b with
  | plain | path => exact Nat.zero_le _
  | counterexample => exact imagePrefix_capacity m M s i hm
  | horn k =>
    rw [buffers,List.length_append]
    exact hornPartial_capacity get k r i hm

def hornWords {m : ℕ} (get : Direct.Job m → Bool) (r i : ℕ) :=
  [m,(callLimit get).val,r,i,m-i,r*m+i]

theorem hornWords_bound {m M : ℕ} (get : Direct.Job m → Bool) (r i g : ℕ)
    (hm : m ≤ M) (hr : r ≤ (callLimit get).val/2) (hi : i ≤ m) :
    ∀ x ∈ hornWords get r i, x ≤ Wire.certificateLimit M g := by
  have hl := (callLimit get).isLt
  have hr' : r ≤ M := by omega
  have h := certificate_grows M g
  have hproduct : r*m+i ≤ Wire.certificateLimit M g := by
    have hb := Nat.add_le_add (Nat.mul_le_mul hr' hm) (hi.trans hm)
    exact hb.trans ((show M*M+M ≤ (2*M+4)*(4*M+3) by nlinarith).trans
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))))
  intro x hx
  simp only [hornWords,List.mem_cons,List.mem_nil_iff,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;> omega

theorem hornWords_pack {m M : ℕ} (get : Direct.Job m → Bool) (r i g K e : ℕ)
    (hm : m ≤ M) (hr : r ≤ (callLimit get).val/2) (hi : i ≤ m)
    (H : Wire.certificateLimit M g ≤ K*(M+1)^e) :
    let W := probeWidth K e M
    let b := Grid.Scan.bitsOf W (hornWords get r i)
    b.length = 6*W ∧ Grid.Scan.readWords W b 6 = hornWords get r i := by
  let W := probeWidth K e M
  have hf (x : ℕ) (hx : x ∈ hornWords get r i) : x < 2 ^ W :=
    bound_fits K e M x ((hornWords_bound get r i g hm hr hi x hx).trans H)
  refine ⟨?_,Grid.Scan.roundtrip _ _ hf⟩
  unfold Grid.Scan.bitsOf
  rw [Grid.ScanDigits.join_length_uniform _ W,List.length_map]
  · rfl
  · intro l hl
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hl
    exact Grid.ScanDigits.encode_length _ _

end Grid.Physical.Static.Memory
