import SixRaw
import SixSites

namespace Andreev.SixCheck

def sixSite (i : ℕ) : ℕ :=
  if i < 570 then auxSite (i / 10)
  else if i < 600 then (i - 570) / 10
  else if i < 620 then 1 + (i - 600) / 10
  else if i < 1799 then externalSite (i - 620)
  else if i = 1799 then externalSite 1180
  else if i < 1806 then 0
  else externalSite 1179

def rhsCode (j : ℕ) : ℕ :=
  if j < 3 then (if j < 2 then 436 else 70) <<< (570 + 10 * j)
  else 1 <<< (620 + (j - 3))

private def scan (check : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n + 1 => check n && scan check n

private theorem scan_sound (check : ℕ → Bool) (n : ℕ) (h : scan check n = true)
    (i : ℕ) (hi : i < n) : check i = true := by
  induction n with
  | zero => exact (Nat.not_lt_zero i hi).elim
  | succ n ih =>
    have step := (Bool.and_eq_true_iff _ _).mp h
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi | rfl
    · exact ih step.2 hi
    · exact step.1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem site_scan :
    scan (fun i => decide (siteWords.read i = sixSite i)) 1807 = true := rfl

theorem siteWords_read_eq (i : ℕ) (hi : i < 1807) : siteWords.read i = sixSite i :=
  of_decide_eq_true (scan_sound _ _ site_scan i hi)

private theorem rhs_scan :
    scan (fun j => decide (packedRow 1807 rightWords j = rhsCode j)) 9 = true := rfl

theorem packedRow_rightWords_eq (j : Fin 9) :
    packedRow 1807 rightWords j.val = rhsCode j.val :=
  of_decide_eq_true (scan_sound _ _ rhs_scan j.val j.isLt)

end Andreev.SixCheck

#print axioms Andreev.SixCheck.siteWords_read_eq
#print axioms Andreev.SixCheck.packedRow_rightWords_eq
