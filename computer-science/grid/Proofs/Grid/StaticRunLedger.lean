import Grid.StaticRunTraffic
import Grid.LiveTraceBits

/-! A clocked static traversal reserves its movement counter beside
its normal control registers. The call site may retain two such
counters while executing a nested controller. -/
namespace Grid.Physical.Static.Run
open Scan Direct Dispatch Succinct SuccinctCost
variable {d B m t : ℕ}

def trafficWidth (M g h : ℕ) := (g+5)*bitsPerWord M+(h+1).size

theorem queryCap_digits (M : ℕ) : queryCap M M < 2^(4*bitsPerWord M) := by
  let w := bitsPerWord M
  let z := 2^w
  have hz : 4*M+7 < z := Nat.lt_size_self _
  have hq : Fetch.accesses M < z^3 := (Live.accesses_bound M).trans_lt
    (Nat.pow_lt_pow_left (show M+4 < z by omega) (by decide))
  have hM : 2*M < z := by omega
  calc
    queryCap M M = Fetch.accesses M*(2*M) := rfl
    _ < z^3*z := Nat.mul_lt_mul_of_le_of_lt hq.le hM (Nat.pow_pos (Nat.two_pow_pos _))
    _ = 2^(4*w) := by
      rw [← pow_succ]
      change (2^w)^4 = 2^(4*w)
      rw [← pow_mul,Nat.mul_comm w 4]

theorem traffic_fits (A : Input B d m t) (h : BoundedPort A.bits) (v : Fin m → Bool)
    (f : Action (Direct.Op m t)) (o : Oracle m t) (ho : OracleAgrees f o) (q : Focus m t)
    (g k : ℕ) (s : List Bool) (hb : B ≤ A.bits.length) (hk : k ≤ steps A.bits.length g) :
    (driveRead A v f o q k (.enter [],s) 0).reads < 2^trafficWidth A.bits.length g (height q.script) := by
  let M := A.bits.length
  let R := height q.script
  let w := bitsPerWord M
  have hm : queryCap B M ≤ queryCap M M := by
    unfold queryCap Fetch.accesses
    exact Nat.mul_le_mul_right _ (Nat.add_le_add_left (Nat.mul_le_mul
      (Nat.mul_le_mul_left 2 hb) (Nat.add_le_add_right hb 1)) 2)
  have hy : (R+1)*queryCap B M < 2^(4*w+(R+1).size) := by
    have H := Nat.mul_lt_mul_of_le_of_lt (Nat.lt_size_self (R+1)).le
      (hm.trans_lt (queryCap_digits M)) (Nat.two_pow_pos _)
    rw [pow_add,Nat.mul_comm (2^(4*w))]
    exact H
  have hc := controller_traffic A h v f o ho q k s
  have hz := Live.add_step_width M g ((R+1)*queryCap B M) _ hy
  have hv := (hc.trans (Nat.mul_le_mul_right _ hk)).trans_lt hz
  convert hv using 2
  unfold trafficWidth
  change (g+5)*w+(R+1).size = (g+1)*w+(4*w+(R+1).size)
  ring

theorem traffic_bits (A : Input B d m t) (h : BoundedPort A.bits) (v : Fin m → Bool)
    (f : Action (Direct.Op m t)) (o : Oracle m t) (ho : OracleAgrees f o) (q : Focus m t)
    (g k : ℕ) (s : List Bool) (hb : B ≤ A.bits.length) (hk : k ≤ steps A.bits.length g) :
    let n := (driveRead A v f o q k (.enter [],s) 0).reads
    let w := trafficWidth A.bits.length g (height q.script)
    (ScanDigits.encode w n).length = w ∧ ScanDigits.decode (ScanDigits.encode w n) = n :=
  ⟨ScanDigits.encode_length ..,ScanDigits.decode_encode (traffic_fits A h v f o ho q g k s hb hk)⟩

theorem trafficWidth_log (M g h : ℕ) :
    trafficWidth M g h ≤ (3*(g+5)+(h+1).size)*(M+2).size := by
  unfold trafficWidth
  rw [add_mul (3*(g+5)),Nat.mul_comm 3 (g+5),Nat.mul_assoc]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (bitsPerWord_log M M le_rfl))
    (Nat.le_mul_of_pos_right _ (Nat.size_pos.mpr (by omega)))

end Grid.Physical.Static.Run
