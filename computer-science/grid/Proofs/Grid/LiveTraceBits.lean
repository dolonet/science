import Grid.LiveTrace

/-! The additional counters of the measured controller have a
fixed bit layout. Their values are taken from the executed prefix,
including prefixes ending before a request is finished. -/
namespace Grid.Physical.Live
open Succinct SuccinctCost Scan Wire Dispatch Fetch SignedHorn
open Grid.ScanDigits (Cursor encode encode_length)
variable {d B : ℕ} {n : Fin d → ℤ}
variable {X : Finset (Point (Fin d))} {l : List (Raw (Fin d) B)}
variable {D : Tape X l} {F : Book D}

def traceWidth (M g : ℕ) := (g+6)*bitsPerWord M+(g+39).size+2

def traceWords {α : Type} (a : Trace α) : List ℕ :=
  [a.fields,a.witness,a.queries,a.jobs]

def tracePayload {α : Type} (M g : ℕ) (a : Trace α) :=
  Grid.Scan.bitsOf (traceWidth M g) (traceWords a)

theorem tracePayload_length {α : Type} (M g : ℕ) (a : Trace α) :
    (tracePayload M g a).length = 4*traceWidth M g := by
  unfold tracePayload Grid.Scan.bitsOf
  rw [Grid.ScanDigits.join_length_uniform _ (traceWidth M g),List.length_map]
  · rfl
  · intro l hl
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hl
    exact encode_length ..

theorem queryMoves_fit (M k : ℕ) :
    queryMoves M k < 2 ^ (2*bitsPerWord M+(k+1).size) := by
  let w := bitsPerWord M
  let b := 2^w
  have hh : 4*M+7 < b := Nat.lt_size_self _
  have hp : 1 ≤ b := Nat.one_le_pow _ _ (by decide)
  have hM : M ≤ b := by omega
  have h₂ : 2*M ≤ b := by omega
  have hb : 2*M ≤ b*b := h₂.trans ((Nat.le_mul_of_pos_right _ (by omega)))
  have ht : 2*M*M ≤ b*b := Nat.mul_le_mul h₂ hM
  have hsum : queryMoves M k ≤ (k+1)*(b*b) := by
    unfold queryMoves
    rw [show 2*M*k*M = k*(2*M*M) by ring, Nat.add_mul,one_mul]
    rw [add_comm (k*(b*b)) (b*b)]
    exact Nat.add_le_add hb (Nat.mul_le_mul_left k ht)
  apply hsum.trans_lt
  calc
    _ < 2^(k+1).size*(b*b) :=
      Nat.mul_lt_mul_of_pos_right (Nat.lt_size_self _) (Nat.mul_pos (by omega) (by omega))
    _ = _ := by
      change 2^(k+1).size*(2^w*2^w) = 2^(2*w+(k+1).size)
      rw [← pow_add,← pow_add,two_mul]
      congr 1
      omega

theorem jobs_fit (M : ℕ) : jobCap M < 2^(3*bitsPerWord M) := by
  have hh : M+4 < 2^bitsPerWord M :=
    (show M+4 ≤ 4*M+7 by omega).trans_lt (Nat.lt_size_self _)
  have hp : (M+4)^3 < (2^bitsPerWord M)^3 := Nat.pow_lt_pow_left hh (by decide)
  rw [← pow_mul,Nat.mul_comm] at hp
  exact (jobCap_bound M).trans_lt hp

theorem add_step_width (M g m k : ℕ) (hm : m < 2^k) :
    steps M g*m < 2^((g+1)*bitsPerWord M+k) := by
  rw [pow_add]
  have hs : steps M g < 2^((g+1)*bitsPerWord M) :=
    Nat.size_le.mp (timeDigits M g (steps M g) le_rfl)
  exact Nat.mul_lt_mul_of_le_of_lt hs.le hm (Nat.two_pow_pos _)

theorem traceAt_values (P : Port F) (b : Engine) (p : Program) (s : List Bool) (t : ℕ) :
    let a := traceAt P b p s t
    let M := P.bits.length
    let g := rank p
    a.fields = outerReads P b p s t ∧
      a.witness ≤ t*witnessCap M ∧ a.queries ≤ t*queryMoves M (g+38) ∧ a.jobs ≤ t*jobCap M := by
  have h : bounded (rank p+38) (code P (root D b p)) := by
    rw [root,gen_code]
    exact compile_short _ _ _ _ (Nat.le_add_right ..)
  have hm := traceTurns_bounds P b (root D b p) t (rank p+38) h ⟨(.enter [],s),0,0,0,0⟩
  have he := congrArg Prod.snd
    (traceTurns_state P b (root D b p) t ⟨(.enter [],s),0,0,0,0⟩)
  refine ⟨he,?_⟩
  simpa only [traceAt,zero_add] using hm

theorem traceAt_fits (P : Port F) (b : Engine) (p : Program) (s : List Bool) (t : ℕ)
    (ht : t ≤ steps P.bits.length (rank p)) :
    let a := traceAt P b p s t
    let M := P.bits.length
    let g := rank p
    ∀ x ∈ traceWords a, x < 2^traceWidth M g := by
  let M := P.bits.length
  let g := rank p
  let W := bitsPerWord M
  obtain ⟨hf,hw,hq,hj⟩ := traceAt_values P b p s t
  have hg : (g+1).size ≤ (g+39).size := Nat.size_le_size (by omega)
  have hfields := outerReads_fit P b p s t ht
  have hwit := (hw.trans (Nat.mul_le_mul_right _ ht)).trans_lt
    (add_step_width M g (witnessCap M) (2*W) (witnessCap_fits M))
  have hquery := (hq.trans (Nat.mul_le_mul_right _ ht)).trans_lt
    (add_step_width M g (queryMoves M (g+38)) (2*W+(g+38+1).size) (queryMoves_fit M (g+38)))
  have hjob := (hj.trans (Nat.mul_le_mul_right _ ht)).trans_lt
    (add_step_width M g (jobCap M) (3*W) (jobs_fit M))
  have H (k : ℕ) (hk : k ≤ traceWidth M g) : 2^k ≤ 2^traceWidth M g :=
    Nat.pow_le_pow_right (by decide) hk
  have hm : meterWidth M g ≤ traceWidth M g := by
    unfold meterWidth traceWidth
    have hu := Nat.mul_le_mul_right W (show g+4 ≤ g+6 by omega)
    exact (Nat.add_le_add hu hg).trans (Nat.le_add_right ..)
  have he (k : ℕ) (hk : k ≤ 5) : (g+1)*W+k*W ≤ (g+6)*W := by
    rw [← Nat.add_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  have hbase : (g+6)*W ≤ traceWidth M g := by
    change (g+6)*W ≤ (g+6)*W+(g+39).size+2
    exact (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  have ht₁ : (g+1)*W+2*W ≤ traceWidth M g := (he 2 (by decide)).trans hbase
  have ht₂ : (g+1)*W+(2*W+(g+38+1).size) ≤ traceWidth M g := by
    change (g+1)*W+(2*W+(g+39).size) ≤ (g+6)*W+(g+39).size+2
    rw [← Nat.add_assoc]
    exact (Nat.add_le_add_right (he 2 (by decide)) _).trans (Nat.le_add_right ..)
  have ht₃ : (g+1)*W+3*W ≤ traceWidth M g := (he 3 (by decide)).trans hbase
  change ∀ x ∈ traceWords (traceAt P b p s t), x < 2^traceWidth M g
  intro x hx
  change x ∈ [_,_,_,_] at hx
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · rw [hf]
    exact hfields.trans_le (H _ hm)
  · exact hwit.trans_le (H _ ht₁)
  · exact hquery.trans_le (H _ ht₂)
  · exact hjob.trans_le (H _ ht₃)

theorem traceAt_roundtrip (P : Port F) (b : Engine) (p : Program) (s : List Bool) (t : ℕ)
    (ht : t ≤ steps P.bits.length (rank p)) :
    let a := traceAt P b p s t
    let M := P.bits.length
    let g := rank p
    (tracePayload M g a).length = 4*traceWidth M g ∧
      Grid.Scan.readWords (traceWidth M g) (tracePayload M g a) 4 = traceWords a := by
  refine ⟨tracePayload_length ..,?_⟩
  exact Grid.Scan.roundtrip _ _ (traceAt_fits P b p s t ht)

end Grid.Physical.Live
