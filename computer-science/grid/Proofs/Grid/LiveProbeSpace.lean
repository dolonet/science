import Grid.LiveProbeTargets

/-! Simultaneous fixed-width words for the outer assignment meter,
request meter and nested seek meter. The existing scalar allocation
and vector blocks can stay occupied during a seek. -/
namespace Grid.Physical.Live
open Succinct SuccinctCost Scan Wire Dispatch Fetch SignedHorn BudgetRun
variable {d B : ℕ} {X : Finset (Point (Fin d))} {l : List (Raw (Fin d) B)}
variable {D : Tape X l} {F : Book D}

def probeWidth (K e M : ℕ) := K.size+e*(M+2).size+1

theorem bound_fits (K e M u : ℕ) (h : u ≤ K*(M+1)^e) : u < 2^probeWidth K e M := by
  have ha : K ≤ 2^K.size := (Nat.lt_size_self _).le
  have hb : (M+1)^e ≤ (2^(M+2).size)^e :=
    Nat.pow_le_pow_left (Nat.le_of_lt ((Nat.lt_succ_self _).trans (Nat.lt_size_self _))) _
  have he : u ≤ 2^(K.size+e*(M+2).size) := by
    apply h.trans
    rw [pow_add,mul_comm e (M+2).size,pow_mul]
    exact Nat.mul_le_mul ha hb
  exact he.trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))

theorem probe_counter_words (g : ℕ) : ∃ K e : ℕ, ∀ {d B : ℕ}
    {X : Finset (Point (Fin d))} {l : List (Raw (Fin d) B)} {D : Tape X l} {F : Book D}
    (P : Port F) (b : Engine) (p : Program) (s : List Bool) (t : ℕ)
    (r : State X l) (f : Family) (a : Job X) (c : Grid.ScanDigits.Cursor) (j : ℕ),
    rank p = g → t ≤ steps P.bits.length g → j ≤ steps P.bits.length 38 →
    (queryBitsOf a).length ≤ P.bits.length →
    let M := P.bits.length
    let ws := [(probeAt P b p s t).reads,(requestProbe P r f b c).reads,(probeRun P r f a j).vector]
    let w := probeWidth K e M
    (Grid.Scan.bitsOf w ws).length = 3*w ∧ Grid.Scan.readWords w (Grid.Scan.bitsOf w ws) 3 = ws := by
  obtain ⟨K,e,h⟩ := probe_poly g
  refine ⟨K,e,?_⟩
  intro d B X l D F P b p s t r f a c j _ ht hj hv
  let M := P.bits.length
  have hmain : steps M g*probeRequestCap M ≤ K*(M+1)^e := h M 0
  let out := (probeAt P b p s t).reads
  let req := (requestProbe P r f b c).reads
  let seek := (probeRun P r f a j).vector
  have ho : out ≤ t*probeRequestCap M :=
    (probeOuter_bound P b (root D b p) t ⟨⟨(.enter [],s),0,0,0,0⟩,0⟩).trans_eq (Nat.zero_add _)
  have hp : probeRequestCap M ≤ steps M g*probeRequestCap M :=
    Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) (Nat.pow_pos (by omega)))
  have hr : req ≤ probeRequestCap M := requestProbe_bound P r f b c
  have hs : seek ≤ probeCap M := (probeRun_bound P r f a j).trans
    (Nat.mul_le_mul hj (Nat.mul_le_mul_left 2 hv))
  let w := probeWidth K e M
  have H (u : ℕ) (hu : u ≤ steps M g*probeRequestCap M) : u < 2^w := bound_fits K e M u (hu.trans hmain)
  have hfit : ∀ u ∈ [out,req,seek], u < 2^w := by
    intro u hu
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hu
    rcases hu with rfl|rfl|rfl
    · exact H _ (ho.trans (Nat.mul_le_mul_right _ ht))
    · exact H _ (hr.trans hp)
    · exact H _ (hs.trans ((Nat.le_add_left _ _).trans hp))
  change (Grid.Scan.bitsOf w [out,req,seek]).length = 3*w ∧
    Grid.Scan.readWords w (Grid.Scan.bitsOf w [out,req,seek]) 3 = [out,req,seek]
  refine ⟨?_,Grid.Scan.roundtrip _ _ hfit⟩
  unfold Grid.Scan.bitsOf
  rw [Grid.ScanDigits.join_length_uniform _ w,List.length_map]
  · rfl
  · intro l hl
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hl
    exact Grid.ScanDigits.encode_length _ _

theorem probe_distance_logarithmic (g K e : ℕ) :
    ∃ C : ℕ, ∀ M, scalarCapacity M g + 3*probeWidth K e M ≤ C*(M+2).size := by
  obtain ⟨A,hA⟩ := scalar_logarithmic g
  refine ⟨A+3*(K.size+e+1),fun M => ?_⟩
  have hm : 1 ≤ (M+2).size := Nat.size_pos.mpr (by omega)
  have h₁ := Nat.le_mul_of_pos_right K.size hm
  have h₂ : probeWidth K e M ≤ (K.size+e+1)*(M+2).size := by
    unfold probeWidth
    rw [add_mul (K.size+e) 1,add_mul K.size e,one_mul]
    omega
  rw [add_mul A, Nat.mul_assoc]
  exact Nat.add_le_add (hA M) (Nat.mul_le_mul_left 3 h₂)

end Grid.Physical.Live
