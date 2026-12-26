import Grid.ApproxRunDNF

/-! Addressed reads and a charged conversion from the framed template
stream to ordinary signed DNF bits. No calls to the optimization
algorithm are used in this conversion. -/
namespace Grid.ApproxRun
open Complexity Complexity.Stream MatchCost

def flagMeter : List Bool → ℕ → Bool × ℕ
  | [], _ => (false,1)
  | b::_, 0 => (b,1)
  | _::bs,j+1 =>
    let r := flagMeter bs j
    (r.1,r.2+1)

theorem flagMeter_value (bits : List Bool) (j : ℕ) :
    (flagMeter bits j).1 = readFlag bits j := by
  induction bits generalizing j with
  | nil => cases j <;> rfl
  | cons b bs ih =>
    cases j with
    | zero => rfl
    | succ j => exact ih j

theorem flagMeter_cost (bits : List Bool) (j : ℕ) :
    (flagMeter bits j).2 ≤ bits.length+1 := by
  induction bits generalizing j with
  | nil => rfl
  | cons b bs ih =>
    cases j with
    | zero => exact Nat.succ_le_succ (Nat.zero_le _)
    | succ j => exact Nat.succ_le_succ (ih j)

def atomMeter {m : ℕ} (bits : List Bool) (i : Fin m) : Option (Bool × ℕ) × ℕ :=
  let a := flagMeter bits (2*(i.val+1))
  let b := flagMeter bits (2*(i.val+1)+1)
  (if a.1 then some (true,i.val) else if b.1 then some (false,i.val) else none,a.2+b.2+2)

theorem atom_value {m : ℕ} (bits : List Bool) (i : Fin m) :
    (atomMeter bits i).1 = ((Complexity.inside (readFrame (m+2) bits).mask) i).map
      (fun b => (b,i.val)) := by
  simp only [atomMeter,flagMeter_value,Complexity.inside,readFrame,Template.mask,
    Fin.val_succ,Fin.coe_castSucc]
  by_cases ha : readFlag bits (2*(i.val+1)) = true <;>
    by_cases hb : readFlag bits (2*(i.val+1)+1) = true <;> simp [ha,hb]

theorem atom_cost {m : ℕ} (bits : List Bool) (i : Fin m) :
    (atomMeter bits i).2 ≤ 2*bits.length+4 := by
  have ha := flagMeter_cost bits (2*(i.val+1))
  have hb := flagMeter_cost bits (2*(i.val+1)+1)
  unfold atomMeter
  dsimp only
  omega

def termOutputBound (m : ℕ) := m*(m+3)+1

def frameCharge (m : ℕ) :=
  (2*frameSize (m+2)+5)*m+1 + m+1 + 16*(m+3)^3 + termOutputBound m

def printFrame (m : ℕ) (bits : List Bool) : List Bool × ℕ :=
  let a := mapScan (atomMeter bits) (List.finRange m)
  let t := a.1.filterMap id
  let out := termBits (outputWidth m) t
  (out,a.2 + m+1 + 16*(m+3)^3 + out.length)

theorem printFrame_value (m : ℕ) (bits : List Bool) :
    (printFrame m bits).1 = termBits (outputWidth m)
      (literals (Complexity.inside (readFrame (m+2) bits).mask)) := by
  simp only [printFrame,mapScan_value,atom_value,List.filterMap_map,Function.comp_def,id,literals]

theorem printFrame_length (m : ℕ) (bits : List Bool) :
    (printFrame m bits).1.length ≤ termOutputBound m := by
  rw [printFrame_value,term_length]
  have hw : outputWidth m+2 ≤ m+3 := Nat.add_le_add_right (Nat.log2_le_self _) 3
  exact Nat.add_le_add_right (Nat.mul_le_mul (literal_count _) hw) _

theorem printFrame_cost (m : ℕ) (bits : List Bool) (h : bits.length ≤ frameSize (m+2)) :
    (printFrame m bits).2 ≤ frameCharge m := by
  have ha := mapScan_bound (atomMeter bits) (List.finRange m)
    (K:=2*frameSize (m+2)+4) (fun i _ => (atom_cost bits i).trans (by omega))
  rw [List.length_finRange] at ha
  have hb := printFrame_length m bits
  change _ ≤ (2*frameSize (m+2)+5)*m+1 at ha
  unfold frameCharge
  change (mapScan (atomMeter bits) (List.finRange m)).2 + m+1 + 16*(m+3)^3 +
    (printFrame m bits).1.length ≤ _
  omega

def printFrameAt (m : ℕ) (bits : List Bool) (j : ℕ) : List Bool × ℕ :=
  let n := frameSize (m+2)
  let k := bits.drop (n*j)
  let one := printFrame m (k.take n)
  (one.1,one.2+bits.length+n+4)

theorem printFrameAt_cost (m : ℕ) (bits : List Bool) (j : ℕ) :
    (printFrameAt m bits j).2 ≤ frameCharge m+bits.length+frameSize (m+2)+4 := by
  have hh : ((bits.drop (frameSize (m+2)*j)).take (frameSize (m+2))).length ≤
      frameSize (m+2) := by rw [List.length_take]; exact min_le_left ..
  exact Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add_right (printFrame_cost _ _ hh) _) _) _

def extractCharge (m L : ℕ) :=
  (frameCharge m+L+frameSize (m+2)+5)*L+1 +
    L*termOutputBound m + 4*m+6 + L + 8*(L+m+1)^2

def extractMeter (m : ℕ) (raw : List Bool) : Option (List Bool) × ℕ :=
  let n := frameSize (m+2)
  let s := raw.length
  let parse := 8*(s+m+1)^2
  if s % n = 0 then
    let a := mapScan (fun i : Fin (s/n) => printFrameAt m raw i.val) (List.finRange (s/n))
    let body := a.1.join
    let head := rowHeader m (outputWidth m)
    (some (head ++ body),a.2+body.length+2*head.length+s+parse)
  else (none,parse)

theorem extractMeter_value (m : ℕ) (raw : List Bool) :
    (extractMeter m raw).1 = extract m raw := by
  simp only [extractMeter,extract,readTemplates,show 0 < m+2 by omega,true_and]
  split
  · simp only [frames,mapScan_value,printFrameAt,printFrame_value,printDNF,
      List.bind,List.map_map,Function.comp_def,Option.map]
  · rfl

private theorem join_bound {α : Type} (L : List (List α)) (K : ℕ)
    (h : ∀ l ∈ L, l.length ≤ K) : L.join.length ≤ L.length*K := by
  induction L with
  | nil => simp
  | cons l L ih =>
    have hl := h l (List.mem_cons_self ..)
    have hL := ih (fun s hs => h s (List.mem_cons_of_mem _ hs))
    rw [List.join,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm (L.length*K)]
    exact Nat.add_le_add hl hL

theorem extractMeter_cost (m : ℕ) (raw : List Bool) :
    (extractMeter m raw).2 ≤ extractCharge m raw.length := by
  let L := raw.length
  let K := frameCharge m+L+frameSize (m+2)+4
  let R := List.finRange (L/frameSize (m+2))
  let A := mapScan (fun i => printFrameAt m raw i.val) R
  let H := rowHeader m (outputWidth m)
  have hl : R.length ≤ L := by simp only [R,List.length_finRange]; exact Nat.div_le_self ..
  have ha := (mapScan_bound (fun i => printFrameAt m raw i.val) R (K:=K)
    (fun i _ => printFrameAt_cost ..)).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left (K+1) hl) 1)
  have hb : A.1.join.length ≤ L*termOutputBound m := by
    refine (join_bound A.1 (termOutputBound m) ?_).trans (Nat.mul_le_mul_right _ ?_)
    · intro l h
      rw [show A.1 = R.map (fun i => (printFrameAt m raw i.val).1) from mapScan_value ..] at h
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
      exact printFrame_length ..
    · rw [show A.1 = R.map (fun i => (printFrameAt m raw i.val).1) from mapScan_value ..,List.length_map]
      exact hl
  have hh : H.length ≤ 2*m+3 := by
    simp only [H,rowHeader,ScanDigits.unary,List.length_append,List.length_replicate,List.length_cons,
      List.length_nil,ScanDigits.encode_length,outputWidth]
    have := Nat.log2_le_self m
    omega
  unfold extractMeter extractCharge
  dsimp only
  split
  · change A.2+A.1.join.length+2*H.length+L+8*(L+m+1)^2 ≤ _
    change _ ≤ (K+1)*L+1 + L*termOutputBound m + 4*m+6 + L + 8*(L+m+1)^2
    have ha' : A.2 ≤ (K+1)*L+1 := ha
    have hc : 2*H.length ≤ 4*m+6 := by omega
    exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add
      (Nat.add_le_add ha' hb) hc) L) (8*(L+m+1)^2)
  · exact Nat.le_add_left ..

end Grid.ApproxRun
