import Grid.ApproxTransferOutput
import Grid.BudgetVerifyMeter
import Grid.CookCostComposition

/-! The table wrapper for the approximation transfer. Rows are in
binary order, with cell zero the least significant bit. The two
guard bits enclose the original input bits. -/
namespace Grid.ApproxRun
open Complexity Tripartite MatchCost

structure Truth where
  arity : ℕ
  bits : List Bool
  full : bits.length = 2^arity

def readTruth (bits : List Bool) : Option Truth :=
  let n := bits.length.log2
  if h : bits.length = 2^n then some ⟨n,bits,h⟩ else none

theorem readTruth_exact (bits : List Bool) (x : Truth) :
    readTruth bits = some x ↔ x.bits = bits := by
  constructor
  · intro hs
    simp only [readTruth] at hs
    split at hs
    · exact congrArg Truth.bits (Option.some.inj hs).symm
    · contradiction
  · intro hs
    rw [← hs]
    have hh : x.bits.length ≠ 0 := by rw [x.full]; exact Nat.ne_of_gt (Nat.two_pow_pos _)
    have hn : x.bits.length.log2 = x.arity := by
      apply Nat.le_antisymm
      · apply Nat.le_of_lt_succ
        apply (Nat.log2_lt hh).mpr
        rw [x.full,pow_succ]
        have := Nat.two_pow_pos x.arity
        omega
      · exact (Nat.le_log2 hh).mpr x.full.ge
    have hg : x.bits.length = 2^x.bits.length.log2 := hn.symm ▸ x.full
    change (if h : x.bits.length = 2^x.bits.length.log2 then _ else none) = some x
    rw [dif_pos hg]
    congr 1
    cases x
    simp only at hn hg
    cases hn
    rfl

def Truth.at (T : Truth) (r : Fin (2^T.arity)) : Bool :=
  T.bits.get (Fin.cast T.full.symm r)

def Truth.meaning (T : Truth) : FunctionOn T.arity :=
  fun x => ∃ j, T.at j = true ∧ inputRow T.arity j = x

@[simp] theorem meaning_index (T : Truth) (r : Fin (2^T.arity)) :
    T.meaning (inputRow T.arity r) ↔ T.at r = true := by
  constructor
  · rintro ⟨j,hj,h⟩
    rwa [(inputRow_injective T.arity) h] at hj
  · exact fun h => ⟨r,h,rfl⟩

def innerRow (m : ℕ) (r : Fin (2^(m+2))) : Fin (2^m) :=
  ⟨(r.val/2) % 2^m,Nat.mod_lt _ (Nat.two_pow_pos _)⟩

theorem innerRow_value (m : ℕ) (r : Fin (2^(m+2))) :
    Complexity.inside (inputRow (m+2) r) = inputRow m (innerRow m r) := by
  funext i
  change r.val.testBit (i.val+1) = ((r.val/2)%2^m).testBit i.val
  have hd : decide (i.val < m) = true := decide_eq_true i.isLt
  simp only [Nat.testBit_mod_two_pow,hd,Bool.true_and]
  simp only [Nat.testBit_to_div_mod,Nat.div_div_eq_div_mul,pow_succ']

def guardRead (T : Truth) (r : Fin (2^(T.arity+2))) : Bool × ℕ :=
  let a := BudgetVerify.getMeter T.bits (Fin.cast T.full.symm (innerRow T.arity r))
  (r.val.testBit 0 && r.val.testBit (T.arity+1) && a.1,a.2+8)

theorem guardRead_value (T : Truth) (r : Fin (2^(T.arity+2))) :
    (guardRead T r).1 = true ↔ guarded T.meaning (inputRow (T.arity+2) r) := by
  simp only [guardRead,BudgetVerify.getMeter_eq,Bool.and_eq_true,guarded,bothEnds,
    innerRow_value,meaning_index,Truth.at]
  rfl

def guardMeter (T : Truth) : Truth × ℕ :=
  let r := mapScan (guardRead T) (List.finRange (2^(T.arity+2)))
  (⟨T.arity+2,r.1,by rw [mapScan_value,List.length_map,List.length_finRange]⟩,r.2)

def guardTable (T : Truth) : Truth := (guardMeter T).1

@[simp] theorem guard_arity (T : Truth) : (guardTable T).arity = T.arity+2 := rfl

theorem guard_count (T : Truth) : (guardTable T).bits.length = 4*T.bits.length := by
  rw [(guardTable T).full,guard_arity,T.full,pow_succ,pow_succ]
  ring

theorem guard_at (T : Truth) (r : Fin (2^(T.arity+2))) :
    (guardTable T).at r = (guardRead T r).1 := by
  have h := mapScan_value (guardRead T) (List.finRange (2^(T.arity+2)))
  have hh := congrArg (fun l : List Bool => l.get? r.val) h
  have ha : r.val < (guardTable T).bits.length := r.isLt.trans_le (guardTable T).full.symm.le
  change (guardTable T).bits.get? r.val = (List.map (fun a => (guardRead T a).1)
    (List.finRange (2^(T.arity+2)))).get? r.val at hh
  rw [List.get?_eq_get ha,List.get?_map] at hh
  have hb : r.val < (List.finRange (2^(T.arity+2))).length := by simp [r.isLt]
  rw [List.get?_eq_get hb] at hh
  simp only [Option.map,List.get_finRange] at hh
  exact Option.some.inj hh

theorem guard_meaning (T : Truth) (x : Image (T.arity+2)) :
    (guardTable T).meaning x ↔ guarded T.meaning x := by
  obtain ⟨r,rfl⟩ := (inputRow_bijective (T.arity+2)).surjective x
  have h := meaning_index (guardTable T) r
  rw [guard_at,guardRead_value] at h
  exact h

def guardCharge (L : ℕ) := (L+9)*(4*L)+1

theorem guard_cost (T : Truth) : (guardMeter T).2 ≤ guardCharge T.bits.length := by
  have hh (r : Fin (2^(T.arity+2))) : (guardRead T r).2 ≤ T.bits.length+8 := by
    have := (Fin.cast T.full.symm (innerRow T.arity r)).isLt
    simp only [guardRead,BudgetVerify.getMeter_eq]
    omega
  have h := mapScan_bound (guardRead T) (List.finRange (2^(T.arity+2)))
    (K:=T.bits.length+8) (fun r _ => hh r)
  simp only [List.length_finRange] at h
  have hn : 2^(T.arity+2) = 4*T.bits.length :=
    (guardTable T).full.symm.trans (guard_count T)
  calc
    (guardMeter T).2 ≤ (T.bits.length+8+1)*2^(T.arity+2)+1 := h
    _ = guardCharge T.bits.length := by rw [hn]; rfl

end Grid.ApproxRun
