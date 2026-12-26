import Grid.LiveTraceBits

/-! Add actual meter fields to the two controllers. The vector and
image blocks are value storage. The scalar allocation is shared by
all modes and remains logarithmic when those blocks are absent. -/
namespace Grid.Physical.Live
open Succinct SuccinctCost Scan Wire Dispatch Fetch SignedHorn
open Grid.ScanDigits (Cursor)
variable {d B : ℕ} {n : Fin d → ℤ}
variable {X : Finset (Point (Fin d))} {l : List (Raw (Fin d) B)}
variable {D : Tape X l} {F : Book D}

def localWidth (M : ℕ) := 3*bitsPerWord M+1

def localWords (P : Port F) (r : State X l) (f : Family) (b : Engine) (s : List Bool)
    (j : ℕ) (u : WalkRegisters X) (k : Kind) (round : ℕ) (v : Vec X) (i : Fin X.card) :=
  let req := requestWithHead P r f b ⟨s,0⟩
  let walk := walkForward P r f (Fetch.limit P r f) j u ⟨s,0⟩ (X.card+1)
  [req.reads,req.value.2.position,walk.reads,walk.value.2.position,
    j,round,(vectorRun P r f k round).reads,i.val,(peek v.val i.val).2]

theorem localWords_fit (P : Port F) (r : State X l) (f : Family) (b : Engine) (s : List Bool)
    (j : ℕ) (u : WalkRegisters X) (k : Kind) (round : ℕ) (v : Vec X) (i : Fin X.card)
    (hj : j ≤ 2*(Fetch.limit P r f).val+3) (hr : round ≤ (Fetch.limit P r f).val/2) :
    ∀ x ∈ localWords P r f b s j u k round v i, x < 2^localWidth P.bits.length := by
  let M := P.bits.length
  let W := bitsPerWord M
  have hB : B ≤ P.bits.length := P.valid.symm ▸ BookTape.bookTape_bound F
  have hc : X.card ≤ M := D.listing.cells.trans hB
  have hM : 4*M+7 < 2^W := Nat.lt_size_self _
  have hb : 1 ≤ W := word_bits_positive M
  have hbound {x a : ℕ} (hx : x < 2^a) (ha : a ≤ localWidth M) : x < 2^localWidth M :=
    hx.trans_le (Nat.pow_le_pow_right (by decide) ha)
  have hlinear : 5*M+4 < 2^(W+1) := by
    rw [pow_succ]
    omega
  have hsq : M*M < 2^(2*W) := by
    calc
      M*M = M^2 := (pow_two M).symm
      _ < (2^W)^2 := Nat.pow_lt_pow_left (by omega) (by decide)
      _ = 2^(2*W) := by rw [← pow_mul,Nat.mul_comm W 2]
  have h₁ := request_counter_bound P r f b ⟨s,0⟩
  have h₂ := walk_counter_bound P r f j u ⟨s,0⟩ hj
  have h₃ := vector_counter_bound P r f k round hr
  have hp := (stored_vector_read P v i).2
  simp only [localWords,List.forall_mem_cons,List.not_mem_nil,false_implies,and_true]
  have hw3 : 3*W ≤ localWidth M := Nat.le_add_right _ _
  have hw2 : 2*W ≤ localWidth M := (Nat.mul_le_mul_right W (by decide : 2 ≤ 3)).trans hw3
  have hw0 : W ≤ 3*W := by omega
  have hw1 : W+1 ≤ localWidth M := Nat.add_le_add_right hw0 1
  refine ⟨hbound (h₁.1.trans_lt (jobs_fit M)) hw3,?_⟩
  have hn₁ := h₁.2
  have hn₂ := h₂.2
  dsimp only at hn₁ hn₂
  rw [Nat.sub_zero] at hn₁ hn₂
  refine ⟨hbound (hn₁.trans_lt (witnessCap_fits M)) hw2,
    hbound (h₂.1.trans_lt hlinear) hw1,hbound (hn₂.trans_lt (witnessCap_fits M)) hw2,
    hbound ((by omega : j ≤ 5*M+4).trans_lt hlinear) hw1,
    hbound ((by omega : round ≤ 5*M+4).trans_lt hlinear) hw1,
    hbound (h₃.trans_lt hsq) hw2,hbound ((i.isLt.trans_le hc).trans (by omega : M < 2^W))
      (hw0.trans hw3),hbound (hp.trans_lt (by omega : 2*M < 2^W))
      (hw0.trans hw3),fun _ => trivial⟩

def localPayload (P : Port F) (r : State X l) (f : Family) (b : Engine) (s : List Bool)
    (j : ℕ) (u : WalkRegisters X) (k : Kind) (round : ℕ) (v : Vec X) (i : Fin X.card) :=
  Grid.Scan.bitsOf (localWidth P.bits.length) (localWords P r f b s j u k round v i)

theorem localPayload_layout (P : Port F) (r : State X l) (f : Family) (b : Engine) (s : List Bool)
    (j : ℕ) (u : WalkRegisters X) (k : Kind) (round : ℕ) (v : Vec X) (i : Fin X.card)
    (hj : j ≤ 2*(Fetch.limit P r f).val+3) (hr : round ≤ (Fetch.limit P r f).val/2) :
    let a := localPayload P r f b s j u k round v i
    (a.length = 9*localWidth P.bits.length) ∧
      Grid.Scan.readWords (localWidth P.bits.length) a 9 = localWords P r f b s j u k round v i := by
  refine ⟨?_,Grid.Scan.roundtrip _ _ (localWords_fit P r f b s j u k round v i hj hr)⟩
  unfold localPayload Grid.Scan.bitsOf
  rw [Grid.ScanDigits.join_length_uniform _ (localWidth P.bits.length),List.length_map]
  · rfl
  · intro l hl
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hl
    exact Grid.ScanDigits.encode_length _ _

def scalarCapacity (M g : ℕ) :=
  Fetch.capacity M g+4*traceWidth M g+meterWidth M 38+9*localWidth M

def totalCapacity (M g : ℕ) (b : Engine) := scalarCapacity M g+auxiliary M b

theorem scalar_allocation (P : Port F) (b : Engine) (p : Program) (s : List Bool) (t : ℕ)
    (r : State X l) (f : Family) (a : Job X) (u : ℕ) (v : WalkRegisters X)
    (ht : t ≤ steps P.bits.length (rank p)) (hu : u ≤ steps P.bits.length 38)
    (j : ℕ) (k : Kind) (round : ℕ) (old : Vec X) (i : Fin X.card)
    (hj : j ≤ 2*(Fetch.limit P r f).val+3) (hr : round ≤ (Fetch.limit P r f).val/2) :
    let M := P.bits.length
    let extra := (tracePayload M (rank p) (traceAt P b p s t)).length +
      (Grid.ScanDigits.encode (meterWidth M 38) (innerReads P r f a u)).length +
      (localPayload P r f b s j v k round old i).length
    occupation P b p s t r f a u v+extra ≤ scalarCapacity M (rank p) := by
  dsimp only
  rw [tracePayload_length,Grid.ScanDigits.encode_length,
    (localPayload_layout P r f b s j v k round old i hj hr).1]
  have H := allocation P b p s t r f a u v ht hu
  unfold scalarCapacity
  omega

theorem payload_horn (P : Port F) (old : Vec X) (v : Fin X.card → Bool) (j : ℕ) (k : Kind) :
    old.val.length+((buildVector v).val.take j).length ≤ auxiliary P.bits.length (.horn k) :=
  vector_live_prefix P old v j

theorem payload_image (P : Port F) (c : Cursor) :
    (prefixRead X.card c []).1.length ≤ auxiliary P.bits.length .counterexample := by
  have H := D.listing.cells.trans (P.valid.symm ▸ BookTape.bookTape_bound F)
  rw [prefixRead_exact,List.reverse_nil,List.nil_append,List.length_take]
  exact (min_le_left ..).trans H

theorem scalar_logarithmic (g : ℕ) :
    ∃ C : ℕ, ∀ M, scalarCapacity M g ≤ C*(M+2).size := by
  obtain ⟨K,hK⟩ := logarithmic g
  let A := 4*(g+6)+(38+4)+9*3
  let c := 4*((g+39).size+2)+(38+1).size+9
  refine ⟨K+3*A+c,fun M => ?_⟩
  have hm : 1 ≤ (M+2).size := Nat.size_pos.mpr (by omega)
  have hW : bitsPerWord M ≤ 3*(M+2).size := by
    have H := Nat.lt_size_self (M+2)
    apply Nat.size_le.mpr
    rw [mul_comm 3,pow_mul]
    have h : 4 ≤ (2^(M+2).size)^2 := Nat.pow_le_pow_left (by omega : 2 ≤ 2^(M+2).size) 2
    rw [pow_succ]
    exact (by omega : 4*M+7 < 4*2^(M+2).size).trans_le (Nat.mul_le_mul_right _ h)
  have he : scalarCapacity M g = Fetch.capacity M g + A*bitsPerWord M+c := by
    dsimp [scalarCapacity,traceWidth,meterWidth,localWidth,A,c]
    ring
  rw [he,add_mul (K+3*A) c,add_mul K (3*A),mul_comm 3 A,mul_assoc A 3]
  exact Nat.add_le_add (Nat.add_le_add (hK M) (Nat.mul_le_mul_left A hW))
    (Nat.le_mul_of_pos_right _ hm)

theorem total_logarithmic (g : ℕ) :
    ∃ C : ℕ, ∀ M, totalCapacity M g .plain ≤ C*(M+2).size ∧
      totalCapacity M g .path ≤ C*(M+2).size := by
  obtain ⟨C,h⟩ := scalar_logarithmic g
  exact ⟨C,fun M => by simpa [totalCapacity,auxiliary] using And.intro (h M) (h M)⟩

end Grid.Physical.Live
