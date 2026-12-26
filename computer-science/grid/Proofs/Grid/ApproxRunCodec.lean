import Grid.ApproxRunTemplates

/-! Writer/reader correspondence for explicit template lists. Each
record is interleaved positive and negative mask bits followed by
the allowed-start bitmap. -/
namespace Grid.ApproxRun
open Complexity

def maskBits : (n : ℕ) → Image n → Image n → List Bool
  | 0, _, _ => []
  | n+1, p, q => p 0 :: q 0 :: maskBits n (p ∘ Fin.succ) (q ∘ Fin.succ)

theorem maskBits_length (n : ℕ) (p q : Image n) :
    (maskBits n p q).length = 2*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [maskBits,List.length_cons,List.length_cons,ih,Nat.mul_succ]

theorem maskBits_read {n : ℕ} (p q : Image n) (i : Fin n) :
    readFlag (maskBits n p q) (2*i.val) = p i ∧
    readFlag (maskBits n p q) (2*i.val+1) = q i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero => exact ⟨rfl,rfl⟩
    | succ i =>
      simp only [Fin.val_succ,Nat.mul_succ,maskBits,readFlag,List.get?_cons_succ]
      exact ih (p ∘ Fin.succ) (q ∘ Fin.succ) i

def writeFrame {n : ℕ} (t : Template n) : List Bool :=
  maskBits n t.positive t.negative ++ List.ofFn t.starts

theorem writeFrame_length {n : ℕ} (t : Template n) :
    (writeFrame t).length = frameSize n := by
  rw [writeFrame,List.length_append,maskBits_length,List.length_ofFn,frameSize]
  omega

private theorem template_ext {n : ℕ} (a b : Template n)
    (hp : a.positive = b.positive) (hn : a.negative = b.negative) (hs : a.starts = b.starts) :
    a = b := by
  cases a
  cases b
  congr

theorem readFrame_written {n : ℕ} (t : Template n) :
    readFrame n (writeFrame t) = t := by
  have hp : (readFrame n (writeFrame t)).positive = t.positive := by
    funext i
    change readFlag (writeFrame t) (2*i.val) = t.positive i
    unfold readFlag writeFrame
    rw [List.get?_append (by rw [maskBits_length]; have := i.isLt; omega)]
    exact (maskBits_read t.positive t.negative i).1
  have hn : (readFrame n (writeFrame t)).negative = t.negative := by
    funext i
    change readFlag (writeFrame t) (2*i.val+1) = t.negative i
    unfold readFlag writeFrame
    rw [List.get?_append (by rw [maskBits_length]; have := i.isLt; omega)]
    exact (maskBits_read t.positive t.negative i).2
  have hs : (readFrame n (writeFrame t)).starts = t.starts := by
    funext i
    change readFlag (writeFrame t) (2*n+i.val) = t.starts i
    unfold readFlag writeFrame
    rw [List.get?_append_right (by rw [maskBits_length]; omega),maskBits_length]
    have h : 2*n+i.val-2*n=i.val := by omega
    rw [h,List.get?_eq_get (by rw [List.length_ofFn]; exact i.isLt),List.get_ofFn]
    rfl
  exact template_ext _ _ hp hn hs

def serialize {n : ℕ} (ts : List (Template n)) : List Bool := ts.bind writeFrame

theorem serialize_length {n : ℕ} (ts : List (Template n)) :
    (serialize ts).length = frameSize n*ts.length := by
  induction ts with
  | nil => simp [serialize]
  | cons a ts ih =>
    rw [serialize,List.cons_bind,List.length_append,writeFrame_length,List.length_cons,Nat.mul_succ]
    change frameSize n + (serialize ts).length = _
    rw [ih,Nat.add_comm]

private theorem at_frame {n : ℕ} (ts : List (Template n)) (i : Fin ts.length) :
    ((serialize ts).drop (frameSize n*i.val)).take (frameSize n) = writeFrame (ts.get i) := by
  induction ts with
  | nil => exact Fin.elim0 i
  | cons a ts ih =>
    cases i using Fin.cases with
    | zero =>
      simp only [Fin.val_zero,Nat.mul_zero,List.drop_zero,List.get_cons_zero,serialize,List.cons_bind]
      simpa only [writeFrame_length] using List.take_left (writeFrame a) (ts.bind writeFrame)
    | succ i =>
      rw [Fin.val_succ,Nat.mul_succ,← List.drop_drop,serialize,List.cons_bind]
      have he := List.drop_left (l₁:=writeFrame a) (l₂:=ts.bind writeFrame)
      rw [writeFrame_length] at he
      rw [he]
      exact ih i

theorem readTemplates_written {n : ℕ} (hn : 0 < n) (ts : List (Template n)) :
    readTemplates n (serialize ts) = some ts := by
  have hp : 0 < frameSize n := Nat.mul_pos (by decide) hn
  have hm : (serialize ts).length % frameSize n = 0 := by
    rw [serialize_length,Nat.mul_mod_right]
  have hd : (serialize ts).length/frameSize n = ts.length := by
    rw [serialize_length,Nat.mul_comm,Nat.mul_div_cancel _ hp]
  rw [readTemplates,if_pos ⟨hn,hm⟩]
  congr 1
  have hL : (frames n (serialize ts)).length = ts.length := by
    simp only [frames,List.length_map,List.length_finRange,hd]
  apply List.ext_get hL
  intro i h₁ h₂
  unfold frames
  rw [List.get_map,List.get_finRange]
  change readFrame n (((serialize ts).drop (frameSize n*i)).take (frameSize n)) = ts.get ⟨i,h₂⟩
  rw [at_frame ts ⟨i,h₂⟩,readFrame_written]

end Grid.ApproxRun
