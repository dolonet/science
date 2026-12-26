import Grid.WriterRunRows

/-! Fixed signed expressions are evaluated on bounded words before a
BookTape row is written. Each plus node preserves the left value while
visiting the right child. The arithmetic emits no temporary signed tape. -/
namespace Grid.WriterRun.Expressions
open Grid.Complexity.Stream Grid.CircuitRun Program

def eval {w : ℕ} (f : WordFile w) : Expr → Program w (Option (Word w))
  | .zero => save [RegLocal.word w 0] (.done (some (RegLocal.word w 0)))
  | .one => save [RegLocal.word w 1] (.done (some (RegLocal.word w 1)))
  | .read r => save [f r] (.done (some (f r)))
  | .plus a b =>
    bindOption (eval f a) (fun u => bindOption (save [u] (eval f b)) (ALU.add u))

theorem eval_value {w : ℕ} (f : WordFile w) (e : Expr)
    (h : e.largest (unpackFile f) < 2^w) :
    (eval f e).value = some (Word.ofNat w (e.eval (unpackFile f))) := by
  induction e with
  | zero | one => simp [eval, Expr.eval, RegLocal.word_eq, value]
  | read r => simp [eval, Expr.eval, value, unpackFile, Word.ofNat_back]
  | plus a b ih₁ ih₂ =>
    change max (max (a.largest (unpackFile f)) (b.largest (unpackFile f)))
      (a.eval (unpackFile f)+b.eval (unpackFile f)) < 2^w at h
    have H₁ := (le_max_left _ _).trans_lt ((le_max_left _ _).trans_lt h)
    have H₂ := (le_max_right _ _).trans_lt ((le_max_left _ _).trans_lt h)
    have hsum := (le_max_right _ _).trans_lt h
    simp only [eval, Expr.eval, value_bindOption, ih₁ H₁, ih₂ H₂, value_save, Option.some_bind,
      ALU.add_value, add_ofNat hsum]

theorem eval_within {w : ℕ} (f : WordFile w) (e : Expr) :
    Within (eval f e) ((e.peak+2)*w+1) := by
  induction e with
  | zero | one | read =>
    apply widen (save_within [_] (done_within (some _)))
    simp [Expr.peak]
    omega
  | plus a b ih₁ ih₂ =>
    rw [eval]
    apply bindOption_within
    · apply widen ih₁
      exact Nat.add_le_add_right (Nat.mul_le_mul_right w (Nat.add_le_add_right (le_max_left ..) _)) _
    · intro u _
      apply bindOption_within
      · apply widen (save_within [u] ih₂)
        have h₀ := Nat.mul_le_mul_right w (Nat.add_le_add_right (le_max_right a.peak (b.peak+1)) 2)
        simp only [Expr.peak, List.length_cons,List.length_nil,Nat.add_mul,one_mul,zero_add] at h₀ ⊢
        omega
      · intro v _
        apply widen (ALU.add_within u v)
        simp only [Nat.add_mul]
        have hz := Nat.zero_le ((Expr.plus a b).peak*w)
        omega

def values {w : ℕ} (f : WordFile w) : List Expr → List (Word w) → Program w (Option (List (Word w)))
  | [],acc => save acc (.done (some acc.reverse))
  | e::tail,acc => bindOption (save acc (eval f e)) (fun v => values f tail (v::acc))

theorem values_value {w : ℕ} (f : WordFile w) (es : List Expr) (acc : List (Word w))
    (h : ∀ e ∈ es, e.largest (unpackFile f) < 2^w) :
    (values f es acc).value =
      some (acc.reverse ++ es.map (fun e => Word.ofNat w (e.eval (unpackFile f)))) := by
  induction es generalizing acc with
  | nil => simp [values, value]
  | cons e t ih =>
    simp only [values, value_bindOption, value_save, eval_value _ _ (h e (by simp)), Option.some_bind,
      ih _ (fun j hj => h j (by simp [hj])), List.reverse_cons,List.append_assoc,List.singleton_append,
      List.map_cons]

theorem values_within {w : ℕ} (f : WordFile w) (es : List Expr) (acc : List (Word w)) (k : ℕ)
    (h : ∀ e ∈ es, e.peak ≤ k) :
    Within (values f es acc) ((acc.length+es.length+k+3)*w+1) := by
  induction es generalizing acc with
  | nil =>
    apply widen (save_within acc (done_within _))
    simp only [List.length_nil,Nat.add_mul,Nat.add_zero]
    have hp := Nat.zero_le (k*w)
    omega
  | cons e t ih =>
    rw [values]
    apply bindOption_within
    · apply widen (save_within acc (eval_within f e))
      have H := Nat.mul_le_mul_right w (h e (by simp))
      simp only [List.length_cons,Nat.succ_eq_add_one,Nat.add_mul,one_mul]
      have Ht := Nat.zero_le (t.length*w)
      omega
    · intro u _
      apply widen (ih (u::acc) (fun j hj => h j (by simp [hj])))
      have he : (u::acc).length+t.length+k+3 = acc.length+(e::t).length+k+3 := by
        simp only [List.length_cons]
        omega
      rw [he]

theorem values_length {w : ℕ} (f : WordFile w) (es : List Expr) (acc out : List (Word w))
    (h : (values f es acc).value = some out) : out.length = acc.length+es.length := by
  induction es generalizing acc with
  | nil =>
    simp [values, value] at h
    rw [← h]
    simp
  | cons e t ih =>
    simp only [values,value_bindOption,value_save] at h
    cases hv : (eval f e).value with
    | none => rw [hv,Option.none_bind] at h; contradiction
    | some a =>
      rw [hv,Option.some_bind] at h
      rw [ih _ h]
      simp only [List.length_cons]
      omega

def lengthOnly (r : Record) : ℕ := (code r.1).length

@[simp] theorem lengthOnly_value (r : Record) : lengthOnly r = (rawRecord r).length := by
  simp [lengthOnly, rawRecord]

theorem lengthOnly_bound (r : Record) : lengthOnly r ≤ 2 := by
  rw [lengthOnly_value]
  exact (rawRecord_shape r).1

end Grid.WriterRun.Expressions
