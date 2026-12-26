import Grid.StaticMemoryLocations

/-! Registers of the path witness reader. The temporary prefix is the
same prefix decoded by `parseCallChoice`. The unread suffix stays on
the read-only witness port, and its head is an index. -/
namespace Grid.Physical.Static.Memory
open Scan Direct Run Charge SignedHorn
open Dispatch (bitsPerWord)
open ScanDigits (encode decode)
open Grid.Physical.Live (probeWidth bound_fits)
variable {d B m t : ℕ}

def stateWords (m : ℕ) : CallState m → List ℕ
  | .inl tag => [tag.val,0,0,0,0]
  | .inr (base,here,remaining,back) => [3,base.val,here.val,remaining.val,back.toNat]

theorem stateWords_length {m : ℕ} (u : CallState m) : (stateWords m u).length = 5 := by
  rcases u with _|⟨_,_,_,_⟩ <;> rfl

theorem stateWords_bound {m : ℕ} (u : CallState m) : ∀ a ∈ stateWords m u, a ≤ 2*m+3 := by
  intro a ha
  rcases u with u | ⟨base,here,left,back⟩
  · simp only [stateWords,List.mem_cons,List.mem_nil_iff,or_false] at ha
    have H := u.isLt
    rcases ha with rfl|rfl|rfl|rfl|rfl <;> omega
  · simp only [stateWords,List.mem_cons,List.mem_nil_iff,or_false] at ha
    have hb := base.isLt
    have hh := here.isLt
    have hl := left.isLt
    rcases ha with rfl|rfl|rfl|rfl|rfl
    · omega
    · omega
    · omega
    · omega
    · cases back <;> simp

def pathPrefix {m : ℕ} (get : Direct.Job m → Bool) (w : List Bool) (j : ℕ) :=
  let fuel := callLimit get
  let init : CallState m := if get .empty then .inl 1 else .inl 0
  callWalk get fuel (callSpan m) j init w (m+1)

theorem pathPrefix_meter {m : ℕ} (get : Direct.Job m → Bool) (w : List Bool) (j : ℕ) :
    (pathPrefix get w j).reads = m+1+j ∧ (pathPrefix get w j).value.2 = w.drop (callSpan m*j) :=
  callWalk_reads_suffix ..

def digitPrefix (m : ℕ) : List Bool → List Bool
  | true :: _ :: t => t.take (callDigits m)
  | _ => []

theorem digitPrefix_length (m : ℕ) (s : List Bool) : (digitPrefix m s).length ≤ callDigits m := by
  rcases s with _|⟨b,_|⟨x,t⟩⟩
  · exact Nat.zero_le _
  · cases b <;> exact Nat.zero_le _
  · cases b <;> simp [digitPrefix,List.length_take]

theorem witnessDigit_fit (m M : ℕ) (hm : m ≤ M) : callDigits m ≤ bitsPerWord M := by
  rw [callDigits,CircuitRun.binarySize_spec,bitsPerWord]
  exact Nat.size_le_size (by omega)

theorem certificate_grows (M g : ℕ) : 7*M+8 ≤ Wire.certificateLimit M g := by
  unfold Wire.certificateLimit
  exact (show 7*M+8 ≤ (2*M+4)*(4*M+3) by nlinarith).trans
    (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega)))

def pathWords {m : ℕ} (get : Direct.Job m → Bool) (w : List Bool) (j : ℕ) :=
  let a := pathPrefix get w j
  [m,(callLimit get).val,j,a.reads,callSpan m,w.length-a.value.2.length,a.value.2.length] ++
    stateWords m a.value.1

theorem pathWords_length {m : ℕ} (get : Direct.Job m → Bool) (w : List Bool) (j : ℕ) :
    (pathWords get w j).length = 12 := by simp only [pathWords,List.length_append,stateWords_length]; rfl

theorem pathWords_bound {m : ℕ} (get : Direct.Job m → Bool) (w : List Bool) (j M g : ℕ)
    (hm : m ≤ M) (hj : j ≤ 2*(callLimit get).val+3)
    (hw : w.length ≤ Wire.certificateLimit M g) : ∀ a ∈ pathWords get w j, a ≤ Wire.certificateLimit M g := by
  have hl := (callLimit get).isLt
  have hspan : callSpan m ≤ 2*m+4 := by
    rw [callSpan,callDigits,CircuitRun.binarySize_spec]
    exact Nat.add_le_add_right (BookTape.size_le_nat _) _
  have hlarge := certificate_grows M g
  obtain ⟨hr,hs⟩ := pathPrefix_meter get w j
  intro a ha
  simp only [pathWords,List.mem_append,List.mem_cons,List.mem_nil_iff,or_false] at ha
  rcases ha with (rfl|rfl|rfl|rfl|rfl|rfl|rfl)|h
  · omega
  · omega
  · omega
  · rw [hr]; omega
  · omega
  · exact (Nat.sub_le ..).trans hw
  · rw [hs,List.length_drop]; exact (Nat.sub_le ..).trans hw
  · exact (stateWords_bound _ _ h).trans (by omega)

def pathBits {m : ℕ} (K e M : ℕ) (get : Direct.Job m → Bool) (w : List Bool) (j : ℕ) :=
  let z := pathPrefix get w j
  let word := probeWidth K e M
  Grid.Scan.bitsOf word (pathWords get w j) ++ digitPrefix m z.value.2

theorem pathBits_spec {m : ℕ} (get : Direct.Job m → Bool) (w : List Bool) (j M g K e : ℕ)
    (hm : m ≤ M) (hj : j ≤ 2*(callLimit get).val+3) (hw : w.length ≤ Wire.certificateLimit M g)
    (H : Wire.certificateLimit M g ≤ K*(M+1)^e) :
    let p := pathBits K e M get w j
    let W := probeWidth K e M
    p.length ≤ 12*W+bitsPerWord M ∧
      Grid.Scan.readWords W (p.take (12*W)) 12 = pathWords get w j ∧
      p.drop (12*W) = digitPrefix m (pathPrefix get w j).value.2 := by
  let W := probeWidth K e M
  let payload := Grid.Scan.bitsOf W (pathWords get w j)
  have hz : payload.length = 12*W := by
    change (Grid.Scan.bitsOf W (pathWords get w j)).length = _
    unfold Grid.Scan.bitsOf
    rw [ScanDigits.join_length_uniform _ W,List.length_map,pathWords_length]
    intro l hl
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hl
    exact ScanDigits.encode_length _ _
  change (payload ++ _).length ≤ 12*W+bitsPerWord M ∧
    Grid.Scan.readWords W ((payload ++ _).take (12*W)) 12 = _ ∧ (payload ++ _).drop (12*W) = _
  rw [← hz,List.take_left,List.drop_left,List.length_append]
  refine ⟨Nat.add_le_add_left ((digitPrefix_length ..).trans (witnessDigit_fit m M hm)) _,?_,rfl⟩
  have h := Grid.Scan.roundtrip W (pathWords get w j) (fun a ha => bound_fits K e M a
    ((pathWords_bound get w j M g hm hj hw a ha).trans H))
  simpa only [pathWords_length] using h

end Grid.Physical.Static.Memory
