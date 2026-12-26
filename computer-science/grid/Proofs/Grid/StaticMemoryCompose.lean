import Grid.StaticMemorySuffix

/-! Simultaneous storage of two static controllers during a concrete
consultation. This bound includes unsuccessful lookup prefixes,
the reader scratch and the service phase on the original witness port. -/
namespace Grid.Physical.Static.Memory
open Scan Direct Run Charge Succinct SuccinctCost SignedHorn
open Dispatch (Mark Stack Machine depth pack pack_spec bitsPerWord)
open Grid.Physical.Live (probeWidth bound_fits)
variable {a b d B m t : ℕ}

def budget (P : File) (M K e : ℕ) :=
  scalar M P K e + BookTape.workspaceBits M + Grid.GuardRun.guardSpace M K e + serviceScalarCap M K e

theorem budget_log (P : File) (K e : ℕ) : ∃ C : ℕ, ∀ M, budget P M K e ≤ C*(M+2).size := by
  obtain ⟨C,hC⟩ := scalar_log P K e
  refine ⟨C+28+(128+K.size+e+1)+(12*(K.size+e+1)+6),fun M => ?_⟩
  have w : 1 ≤ (M+2).size := Nat.size_pos.mpr (by omega)
  have hs : BookTape.workspaceBits M ≤ 28*(M+2).size := by
    rw [BookTape.workspace_logarithmic,show (28:ℕ) = 20+8 by decide,Nat.add_mul]
    exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ w) _
  let W := (M+2).size
  calc
    budget P M K e ≤ C*W+28*W+(128+K.size+e+1)*W+(12*(K.size+e+1)+6)*W :=
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (hC M) hs) (Grid.GuardRun.guardSpace_log K e M))
        (serviceScalar_log K e M)
    _ = _ := by ring

def outerUse (A : Input B d m t) (P : File) (w : List Bool) (i j : ℕ) :=
  let c := (prefixCost A P w i).value.1
  standby A.bits.length P+(pack c).length+(controllerFrame A (first P.root) c j).length

theorem outer_use_bound (A : Input B d m t) (ht : TrueInput A) (P : File)
    (w : List Bool) (i j K e : ℕ) : outerUse A P w i j ≤ scalar A.bits.length P K e := by
  let M := A.bits.length
  let c := (prefixCost A P w i).value.1
  have hs : (pack c).length ≤ (3*(height P.root+1))*(M+2).size := by
    rw [(pack_spec c).1,mul_comm 3,mul_assoc]
    exact Nat.mul_le_mul (Nat.add_le_add_right (outer_stack A P w i) 1) (bitsPerWord_log _ _ ht.1)
  have hf := outer_frame A ht P w i j
  change standby M P+(pack c).length+(controllerFrame A (first P.root) c j).length ≤ _
  have hsum : (pack c).length+(controllerFrame A (first P.root) c j).length ≤
      (12*sizeCode P.root+12)*(M+2).size := by
    apply (Nat.add_le_add hs hf).trans
    rw [← Nat.add_mul]
    exact Nat.mul_le_mul_right _ (by unfold sizeCode; omega)
  rw [Nat.add_assoc]
  exact (Nat.add_le_add_left hsum _).trans (Nat.le_add_right ..)

def activeFrames (A : Input B d m t) (P : File) (w : List Bool) (i j : ℕ)
    (u : Env a b m t) (r : State a b) (l : Family) (a' : Direct.Job m) (n k : ℕ) :=
  (controllerFrame A (first P.root) (prefixCost A P w i).value.1 j).length +
  (controllerFrame A (second u r l a') (job A u.asSub r l a' n).value.1 k).length

def nestedUse (A : Input B d m t) (P : File) (w : List Bool) (i j : ℕ)
    (u : Env a b m t) (r : State a b) (l : Family) (a' : Direct.Job m) (n k f s K e : ℕ) :=
  let M := A.bits.length
  let get := reply A u.asSub r l
  let tail := (prefixCost A P w i).value.2
  let control := stackUse A P w i u r l a' n + activeFrames A P w i j u r l a' n k
  let clock := Grid.Scan.bitsOf (probeWidth K e M) (fields A P w i u r l a' n)
  standby M P + control + clock.length + BookTape.workspaceBits M + Grid.GuardRun.guardSpace M K e +
    (serviceScalar M K e get P.engine tail f s).length+(buffers m get P.engine tail f s).length

theorem nested_use_bound (A : Input B d m t) (ht : TrueInput A) (P : File) (w : List Bool) (i j : ℕ)
    (s : Stack B) (u : Env a b m t) (r : State a b) (l : Family) (a' : Direct.Job m) (n k f c K e : ℕ)
    (h : Run.locate A (first P.root) s = some (Focus.start u (.consult r l)))
    (hw : w.length ≤ Wire.certificateLimit A.bits.length P.grade)
    (hi : i ≤ Dispatch.steps A.bits.length P.grade) (hn : n ≤ Dispatch.steps A.bits.length 38)
    (hs : ServicePrefix (reply A u.asSub r l) P.engine f c)
    (H : reserve A.bits.length P ≤ K*(A.bits.length+1)^e) :
    nestedUse A P w i j u r l a' n k f c K e ≤ budget P A.bits.length K e + Fetch.auxiliary A.bits.length P.engine := by
  let M := A.bits.length
  let W := probeWidth K e M
  have hM : m ≤ M := A.cells.trans ht.1
  have hr := outer_suffix_length A P w i
  have hcert : Wire.certificateLimit M P.grade ≤ K*(M+1)^e := (Nat.le_add_left ..).trans H
  have hb := buffers_bound m M (reply A u.asSub r l) P.engine (prefixCost A P w i).value.2 f c hM
  have hv := serviceScalar_bound M P.grade K e (reply A u.asSub r l) P.engine (prefixCost A P w i).value.2 f c
    hM hs (hr.trans hw) hcert
  have hf := both_prefix_frames A ht P w i j s u r l a' n k h
  have hk := stack_reservation A ht P w i s u r l a' n h
  have hc := (fields_pack A ht P w i s u r l a' n h hw hi hn K e H).1
  have hlo : stackUse A P w i u r l a' n+activeFrames A P w i j u r l a' n k ≤
      (12*sizeCode P.root+12)*(M+2).size := by
    apply (Nat.add_le_add hk hf).trans
    rw [← Nat.add_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  unfold nestedUse budget scalar
  dsimp only at hc ⊢
  rw [hc]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add_right (Nat.add_le_add_left hlo _) (5*W)) _) _) hv) hb

end Grid.Physical.Static.Memory
