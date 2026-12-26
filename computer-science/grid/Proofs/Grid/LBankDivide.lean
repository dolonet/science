import Grid.LBankArith

/-! Division and remainder use the same seven scratch tracks.
Zero denominators obey the natural-number conventions. -/
namespace Grid.LBank
open Closed Code Closed.Register Closed.Macro
open Grid.Register (Expr Op)
open Grid.Register.RSpace (Small allowance need depth allowance_base)
variable {r b : ℕ}

def scratch (n : ℕ) (h : n ≤ 9) : Fin n → Fin (r+10) :=
  fun i => tmp (Fin.castLE h i)

theorem scratch_inj (n : ℕ) (h : n ≤ 9) : Function.Injective (scratch (r:=r) n h) :=
  fun _ _ he => Fin.ext (congrArg (@Fin.val (r+10)) he)

def dv (r : ℕ) : Division (r+10) := ⟨_,scratch_inj 7 (by decide)⟩

def takeTemp (a : Fin (r+10)) (b : ℕ) : Script r := copyLimited a (reg b)

theorem Writes.take {src : Tape} {w : ℕ} {v u : File r} {p : Script r}
    (hu : Fits u w) (hb : b < r) (hs : Same b v u) (he : Changes p src w v [] u)
    {t : Fin (r+10)} (ht : t ≠ reg b) {n : ℕ} (hn : u t = n) :
    Writes (p ≫ₛ takeTemp t b) src w b v n := by
  refine ⟨_,updates_fit hu (reg b) _ (hu t),hs.trans (Same.write _ hb le_rfl _),
    ?_,he.seq (copy_changes src w u ht)⟩
  simpa using hn

def divide (b j : ℕ) : Script r :=
  let d := dv r
  erase d.flag ≫ₛ quotient d.q d.rem (reg b) (reg j) d.divisor d.flag d.a d.b d.scratch

theorem divide_spec (src : Tape) (w : ℕ) (v : File r) (hw : 0 < w) (hv : Fits v w)
    (b j : ℕ) : ∃ u : File r, Fits u w ∧ Same r v u ∧
      u (dv r).q = v (reg b) / v (reg j) ∧ u (dv r).rem = v (reg b) % v (reg j) ∧
      Changes (divide b j) src w v [] u := by
  let d := dv r
  let z := Function.update v d.flag 0
  have hz : Fits z w := updates_fit hv _ _ (Nat.two_pow_pos w)
  have he (i : ℕ) : z (reg i) = v (reg i) := by
    have hi : reg i ≠ d.flag := reg_tmp i 3
    simp [z,hi]
  obtain ⟨u,hu,hp,hq,hr,_,h⟩ := d.quotient_changes src w z hz hw
    (num:=reg b) (den:=reg j) (reg_tmp b 1) (reg_tmp b 2) (reg_tmp j 2) (by simp [z])
  rw [he,he] at hq hr
  exact ⟨u,hu,fun i _ => (hp (reg i) (fun k => reg_tmp i (Fin.castLE (by decide) k))).trans
    (he i),hq,hr,(erase_changes src w v d.flag).seq h⟩

def divMod (rem : Bool) (b j : ℕ) : Script r :=
  divide b j ≫ₛ takeTemp (if rem then (dv r).rem else (dv r).q) b

theorem divMod_spec (rem : Bool) (b j : ℕ) :
    Realizes (divMod (r:=r) rem b j) b j (if rem then Nat.mod else Nat.div) := by
  intro src w v hw hv hb _
  obtain ⟨u,hu,hs,hq,hr,he⟩ := divide_spec src w v hw hv b j
  cases rem
  · exact Writes.take hu hb (hs.down hb.le) he (reg_tmp b 0).symm hq
  · exact Writes.take hu hb (hs.down hb.le) he (reg_tmp b 1).symm hr

end Grid.LBank
