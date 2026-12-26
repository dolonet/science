import Grid.RegisterRows

/-! Counting each distinct name at its final occurrence implements
the signed width checks even when the file contains repetitions. -/
namespace Grid.Register
variable {ι κ : Type}
open Physical Physical.Direct Physical.Static
open Scan (Engine Family Side Fold)
variable {l : Limit} {a b : ℕ}

variable {C : Context ι} {x : ι → Document l}
variable {r : ∀ i, Fin (x i).t} {s : Side}


theorem accumulate_le (f : ℕ → ℕ) (k n c : ℕ) : Wire.accumulate f c k n ≤ c+n := by
  induction n generalizing k c with
  | zero => rfl
  | succ n ih =>
    rw [Wire.accumulate]
    apply (ih _ _).trans
    split <;> omega

theorem accumulate_add (f : ℕ → ℕ) (k n c j : ℕ) :
    Wire.accumulate f (c+j) k n = c+Wire.accumulate f j k n := by
  induction n generalizing k j with
  | zero => rfl
  | succ n ih =>
    rw [Wire.accumulate,Wire.accumulate]
    split
    · exact ih _ _
    · rw [Nat.add_assoc,ih]

theorem accumulate_step (f : ℕ → ℕ) (k n : ℕ) :
    Wire.accumulate f 0 k (n+1) =
      if Wire.contains f (f k) (k+1) n then Wire.accumulate f 0 (k+1) n
      else Wire.accumulate f 0 (k+1) n + 1 := by
  rw [Wire.accumulate]; split
  · rfl
  · exact (accumulate_add _ _ _ 1 0).trans (Nat.add_comm ..)

theorem entries_code (F : Fields l) (h : Linked C x) (hr : Have C (fun i => (r i).val)) (s : Side) :
    Have C (fun i => Wire.accumulate (get (x i) (r i) s) 0 0 (len (x i) (r i) s)) := by
  let n i := len (x i) (r i) s
  let a i j := Wire.accumulate (get (x i) (r i) s) 0 (n i-j) j
  have hn : Have C n := F.length h r hr s
  have hh : Have C (fun i => a i (n i)) := by
    refine hn.loop hn a (Have.const 0) ?_ ?_
    · have hl : Linked (frame C n a) (fun z => x z.1) := fun z => h z.1
      have hh := hr.inFrame n a
      have hm := top_code hn a
      have hg := F.number hl (fun z => r z.1) hh s _ hm (top_lt n)
      have hc := contains_code (s:=s) F hl (r:=fun z => r z.1) hh hg (hm.add (Have.const 1))
        (counter C n a) (by
          intro z; change top n z + 1 + z.2.val ≤ n z.1
          unfold top; have := z.2.isLt; omega)
      have ha := current C n a
      apply (hc.branch ha (ha.add (Have.const 1))).congr
      intro z; dsimp only [a,get,top]
      rw [accumulate_step]
      have := z.2.isLt
      rw [show n z.1 - (z.2.val+1) + 1 = n z.1 - z.2.val by omega]
    · intro i j hj
      exact (accumulate_le _ _ _ 0).trans (by rw [zero_add]; exact hj)
  exact hh.congr (by intro i; simp [a,n])

end Grid.Register
