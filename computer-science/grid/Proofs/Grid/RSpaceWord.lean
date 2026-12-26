import Grid.CircuitRunArithmetic
import Grid.RegisterSyntax

/-! Measured arithmetic on fixed-width binary words. The counts are
executed whole-word passes. Multiplication and division charge a pass
only when its branch is actually taken, including early stops. -/
namespace Grid.Register.RSpace
open CircuitRun

structure Work (α : Type) where
  result : α
  passes : ℕ

def mulPass {w : ℕ} (a : Word w) : ℕ → Word w → ℕ → Work (Option (Word w))
  | 0,v,c => ⟨some v,c+1⟩
  | j+1,v,c =>
    match v.add a with
    | none => ⟨none,c+2⟩
    | some u => mulPass a j u (c+3)

def divPass {w : ℕ} (d : Word w) : ℕ → Word w → Word w → ℕ → Work (Option (Word w × Word w))
  | 0,r,q,c => ⟨some (q,r),c+1⟩
  | n+1,r,q,c =>
    if d.le r then
      match r.sub d with
      | none => ⟨none,c+3⟩
      | some r' => match q.add (Word.ofNat w 1) with
        | none => ⟨none,c+4⟩
        | some q' => divPass d n r' q' (c+5)
    else ⟨some (q,r),c+2⟩

def mulWork {w : ℕ} (a : Word w) (j : ℕ) (v : Word w) := mulPass a j v 0
def divWork {w : ℕ} (d : Word w) (j : ℕ) (r q : Word w) := divPass d j r q 0

theorem mulPass_eq {w : ℕ} (a : Word w) (j : ℕ) (v : Word w) (c : ℕ) :
    (mulPass a j v c).result = a.mulLoop j v := by
  induction j generalizing v c with
  | zero => rfl
  | succ j ih => simp only [mulPass,Word.mulLoop]; cases v.add a <;> simp [Option.bind,ih]

theorem divPass_eq {w : ℕ} (d : Word w) (j : ℕ) (r q : Word w) (c : ℕ) :
    (divPass d j r q c).result = d.divLoop j r q := by
  induction j generalizing r q c with
  | zero => rfl
  | succ j ih =>
    simp only [divPass,Word.divLoop]
    split
    · cases r.sub d with
      | none => rfl
      | some u => cases hq : q.add (Word.ofNat w 1) <;> simp [Bind.bind,Option.bind,hq,ih]
    · rfl

theorem mulWork_eq {w : ℕ} (a : Word w) (j : ℕ) (v : Word w) :
    (mulWork a j v).result = a.mulLoop j v := mulPass_eq a j v 0

theorem divWork_eq {w : ℕ} (d : Word w) (j : ℕ) (r q : Word w) :
    (divWork d j r q).result = d.divLoop j r q := divPass_eq d j r q 0

theorem mulPass_passes {w : ℕ} (a : Word w) (j : ℕ) (v : Word w) (c : ℕ) :
    (mulPass a j v c).passes ≤ c+3*(j+1) := by
  induction j generalizing v c with
  | zero => change c+1 ≤ c+3; omega
  | succ j ih =>
    simp only [mulPass]
    split
    · change c+2 ≤ _; omega
    · rename_i u _
      have h := ih u (c+3)
      omega

theorem divPass_passes {w : ℕ} (d : Word w) (j : ℕ) (r q : Word w) (c : ℕ) :
    (divPass d j r q c).passes ≤ c+5*(j+1) := by
  induction j generalizing r q c with
  | zero => change c+1 ≤ c+5; omega
  | succ j ih =>
    simp only [divPass]
    split
    · split
      · change c+3 ≤ _; omega
      · split
        · change c+4 ≤ _; omega
        · rename_i r' _ _ q' _
          have h := ih r' q' (c+5)
          omega
    · change c+2 ≤ _; omega

theorem mulWork_passes {w : ℕ} (a : Word w) (j : ℕ) (v : Word w) :
    (mulWork a j v).passes ≤ 3*(j+1) := by simpa [mulWork] using mulPass_passes a j v 0

theorem divWork_passes {w : ℕ} (d : Word w) (j : ℕ) (r q : Word w) :
    (divWork d j r q).passes ≤ 5*(j+1) := by simpa [divWork] using divPass_passes d j r q 0

def asWord (w : ℕ) (b : Bool) : Word w := Word.ofNat w b.toNat

def divide {w : ℕ} (a b : Word w) : Work (Option (Word w × Word w)) :=
  let z := Word.ofNat w 0
  if b.le z then ⟨some (z,a),1⟩
  else let t := divWork b a.value a z; ⟨t.result,t.passes+2⟩

def operator {w : ℕ} (o : Op) (a b : Word w) : Work (Option (Word w)) :=
  match o with
  | .plus => ⟨a.add b,1⟩
  | .minus => if b.le a then ⟨a.sub b,2⟩ else ⟨some (Word.ofNat w 0),1⟩
  | .times => let r := mulWork a b.value (Word.ofNat w 0); ⟨r.result,r.passes+1⟩
  | .quot => let r := divide a b; ⟨r.result.map Prod.fst,r.passes⟩
  | .rem => let r := divide a b; ⟨r.result.map Prod.snd,r.passes⟩
  | .eq => if a.le b then ⟨some (asWord w (b.le a)),2⟩ else ⟨some (asWord w false),1⟩
  | .le => ⟨some (asWord w (a.le b)),1⟩
  | .lt => ⟨some (asWord w (!(b.le a))),1⟩
  | .largest => ⟨some (if a.le b then b else a),1⟩
  | .smallest => ⟨some (if a.le b then a else b),1⟩

theorem divide_exact {w : ℕ} (a b : Word w) : (divide a b).result =
    some (Word.ofNat w (a.value/b.value),Word.ofNat w (a.value%b.value)) := by
  have hz : (Word.ofNat w 0).value = 0 := Word.ofNat_value (Nat.two_pow_pos w)
  unfold divide
  dsimp only
  by_cases hb : b.value = 0
  · have H : b.le (Word.ofNat w 0) = true := (Word.le_spec ..).mpr (by rw [hb,hz])
    simp [H,hb,Word.ofNat_back]
  · have H : b.le (Word.ofNat w 0) ≠ true := fun h => hb (by
      have H' := (Word.le_spec ..).mp h
      omega)
    rw [if_neg H]
    change (divWork b a.value a (Word.ofNat w 0)).result = _
    rw [divWork_eq]
    exact Word.divMod_exact a b (by omega)

theorem word_le_decide {w : ℕ} (a b : Word w) : a.le b = decide (a.value ≤ b.value) := by
  rw [Bool.eq_iff_iff]
  simp [Word.le_spec]

theorem operator_exact {w : ℕ} (o : Op) (a b : Word w) (h : o.run a.value b.value < 2^w) :
    (operator o a b).result = some (Word.ofNat w (o.run a.value b.value)) := by
  cases o with
  | plus => exact Word.add_exact _ _ h
  | minus =>
    by_cases H : b.value ≤ a.value
    · simpa only [operator,if_pos ((Word.le_spec ..).mpr H),Op.run] using Word.sub_exact a b H
    · rw [show (Op.minus.run a.value b.value) = 0 from Nat.sub_eq_zero_of_le (by omega)]
      simp [operator,word_le_decide,H]
  | times =>
    simp only [operator,mulWork_eq]
    exact Word.mul_exact a b h
  | quot => simp only [operator,divide_exact]; rfl
  | rem => simp only [operator,divide_exact]; rfl
  | eq =>
    simp only [operator,word_le_decide,decide_eq_true_eq,Op.run,asWord]
    by_cases H : a.value ≤ b.value
    · have he : (b.value ≤ a.value) = (a.value = b.value) := propext (by omega)
      simp [H,he]
    · have he : a.value ≠ b.value := by omega
      simp [H,he]
  | le => simp [operator,word_le_decide,Op.run,asWord]
  | lt =>
    simp only [operator,word_le_decide,Op.run,asWord]
    have he : (!(decide (b.value ≤ a.value))) = decide (a.value < b.value) := by
      rw [Bool.eq_iff_iff]; simp
    rw [he]
  | largest =>
    by_cases H : a.value ≤ b.value
    · simp [operator,word_le_decide,Op.run,H,max_eq_right H,Word.ofNat_back]
    · simp [operator,word_le_decide,Op.run,H,max_eq_left (by omega : b.value ≤ a.value),Word.ofNat_back]
  | smallest =>
    by_cases H : a.value ≤ b.value
    · simp [operator,word_le_decide,Op.run,H,min_eq_left H,Word.ofNat_back]
    · simp [operator,word_le_decide,Op.run,H,min_eq_right (by omega : b.value ≤ a.value),Word.ofNat_back]

theorem divide_passes {w : ℕ} (a b : Word w) : (divide a b).passes ≤ 6*(a.value+1)+2 := by
  unfold divide
  dsimp only
  split
  · change 1 ≤ _; omega
  · change (divWork b a.value a (Word.ofNat w 0)).passes+2 ≤ _
    have h := divWork_passes b a.value a (Word.ofNat w 0); omega

theorem operator_passes {w : ℕ} (o : Op) (a b : Word w) :
    (operator o a b).passes ≤ 8*(a.value+b.value+1) := by
  have hm := mulWork_passes a b.value (Word.ofNat w 0)
  have hd := divide_passes a b
  cases o <;> simp only [operator] <;> (try split) <;> (try dsimp only) <;> omega

end Grid.Register.RSpace
