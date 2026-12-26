import Grid.GreedyRunStackCompose
import Grid.GreedyRunCapture
import Grid.CookCostBitFormat

/-! A binary register is a stack with least significant digit at the
top. Increment pops the initial run of ones and restores an equal
number of zeros. The spill stack is empty on return. -/
namespace Grid.GreedyRun.Increment
open ApproxRun Pipeline.Binary Control
open Stacks (Trace)

def inc : List Bool → List Bool
  | [] => [true]
  | false::bs => true::bs
  | true::bs => false::inc bs

theorem inc_value (bs : List Bool) : value (inc bs) = value bs+1 := by
  induction bs with
  | nil => rfl
  | cons b bs ih => cases b <;> simp only [inc,value_cons,Bool.toNat_false,Bool.toNat_true,ih] <;> omega

theorem inc_nonempty (bs : List Bool) : inc bs ≠ [] := by
  rcases bs with _|⟨(_|_),bs⟩ <;> simp [inc]

def Canonical : List Bool → Prop
  | [] => True
  | b::bs => Canonical bs ∧ (bs = [] → b = true)

theorem proper_inc (bs : List Bool) (h : Canonical bs) : Canonical (inc bs) := by
  induction bs with
  | nil => exact ⟨True.intro,fun _ => rfl⟩
  | cons b bs ih =>
    cases b
    · exact ⟨h.1,fun _ => rfl⟩
    · exact ⟨ih h.1,fun e => False.elim (inc_nonempty bs e)⟩

theorem proper_positive {bs : List Bool} (h : Canonical bs) (hn : bs ≠ []) : 0 < value bs := by
  induction bs with
  | nil => contradiction
  | cons b bs ih =>
    cases bs with
    | nil => have hb := h.2 rfl; subst b; decide
    | cons x xs =>
      have H := ih h.1 (List.cons_ne_nil _ _)
      change 0 < b.toNat+2*value (x::xs)
      omega

theorem proper_inj {a b : List Bool} (ha : Canonical a) (hb : Canonical b) (h : value a = value b) : a = b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons x xs => have H := proper_positive hb (List.cons_ne_nil _ _); rw [value_nil] at h; omega
  | cons x xs ih =>
    cases b with
    | nil => have H := proper_positive ha (List.cons_ne_nil _ _); rw [value_nil] at h; omega
    | cons y ys =>
      have H := h
      simp only [value_cons] at H
      have hx : x = y := by cases x <;> cases y <;> simp_all <;> omega
      subst y
      exact congrArg (x::·) (ih ha.1 hb.1 (by omega))

def numeral : ℕ → List Bool
  | 0 => []
  | n+1 => inc (numeral n)

@[simp] theorem numeral_value (n : ℕ) : value (numeral n) = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [numeral,inc_value,ih]

theorem numeral_proper (n : ℕ) : Canonical (numeral n) := by
  induction n with
  | zero => trivial
  | succ n ih => exact proper_inc _ ih

theorem power_numeral (n : ℕ) : numeral (2^n) = List.replicate n false ++ [true] := by
  have h : Canonical (List.replicate n false ++ [true]) ∧
      value (List.replicate n false ++ [true]) = 2^n := by
    induction n with
    | zero => exact ⟨⟨True.intro,fun _ => rfl⟩,rfl⟩
    | succ n ih =>
      rw [List.replicate_succ,List.cons_append,value_cons,Bool.toNat_false,zero_add,ih.2,pow_succ]
      exact ⟨⟨ih.1,by simp⟩,Nat.mul_comm ..⟩
  exact proper_inj (numeral_proper _) h.1 (by rw [numeral_value,h.2])

abbrev Label := Fin 6
abbrev regState := Capture.Memory

def scan : Label := 0
def carry : Label := 1
def writeOne : Label := 2
def restore : Label := 3
def putBack : Label := 4
def done : Label := 5

def machine (r spill : Fin Capture.tracks) : Stacks.Machine Label Mark Capture.tracks where
  start := scan
  halt q := q.val == 5
  command q _ := match q.val with
    | 0 => .pop r (fun x => match x with | some .one => carry | _ => writeOne)
    | 1 => .push spill .zero scan
    | 2 => .push r .one restore
    | 3 => .pop spill (fun x => match x with | none => done | some _ => putBack)
    | 4 => .push r .zero restore
    | _ => .act done .stay none

def pack (r spill : Fin Capture.tracks) (saved : regState) (bits : List Bool) (n : ℕ) : regState :=
  Function.update (Function.update saved r (bits.map Mark.bit)) spill (List.replicate n Mark.zero)

def conf (r spill : Fin Capture.tracks) (saved : regState) (h : Head) (out : List Bool)
    (q : Label) (bits : List Bool) (n : ℕ) : Stacks.State Label Mark Capture.tracks :=
  ⟨q,h,pack r spill saved bits n,out⟩

private theorem pack_r (r spill : Fin Capture.tracks) (h : r ≠ spill) (saved : regState)
    (bs : List Bool) (n : ℕ) : pack r spill saved bs n r = bs.map Mark.bit := by simp [pack,h]

@[simp] private theorem pack_spill (r spill : Fin Capture.tracks) (saved : regState)
    (bs : List Bool) (n : ℕ) : pack r spill saved bs n spill = List.replicate n Mark.zero := by simp [pack]

private theorem update_r (r spill : Fin Capture.tracks) (h : r ≠ spill) (saved : regState)
    (bs cs : List Bool) (n : ℕ) : Function.update (pack r spill saved bs n) r (cs.map Mark.bit) =
      pack r spill saved cs n := by
  funext i
  by_cases a : i = r
  · subst i; simp [pack,h]
  · simp [pack,Function.update,a]

private theorem update_spill (r spill : Fin Capture.tracks) (saved : regState)
    (bs : List Bool) (n m : ℕ) :
    Function.update (pack r spill saved bs n) spill (List.replicate m Mark.zero) = pack r spill saved bs m := by
  funext i
  by_cases a : i = spill <;> simp [pack,Function.update,a]

private theorem restore_trace (r spill : Fin Capture.tracks) (H : r ≠ spill) (saved : regState)
    (h : Head) (out : List Bool) (bits : List Bool) (n : ℕ) :
    Trace (machine r spill) (2*n+1) (conf r spill saved h out restore bits n)
      (conf r spill saved h out done (List.replicate n false ++ bits) 0) := by
  induction n generalizing bits with
  | zero =>
    have he : (machine r spill).step (conf r spill saved h out restore bits 0) =
        conf r spill saved h out done bits 0 := by
      simp only [Stacks.Machine.step,machine,conf,restore,pack_spill,List.replicate,List.head?_nil,List.tail_nil]
      exact congrArg (fun s => Stacks.State.mk done h s out) (update_spill r spill saved bits 0 0)
    rw [Nat.mul_zero,List.replicate,List.nil_append,← he]
    exact Trace.single rfl
  | succ n ih =>
    let t := conf r spill saved h out putBack bits n
    have e₁ : (machine r spill).step (conf r spill saved h out restore bits (n+1)) = t := by
      simp only [Stacks.Machine.step,machine,conf,restore,pack_spill,List.replicate_succ,List.head?_cons,List.tail_cons,t]
      exact congrArg (fun s => Stacks.State.mk putBack h s out) (update_spill r spill saved bits (n+1) n)
    have e₂ : (machine r spill).step t = conf r spill saved h out restore (false::bits) n := by
      simp only [Stacks.Machine.step,machine,conf,t,putBack,pack_r r spill H]
      exact congrArg (fun s => Stacks.State.mk restore h s out) (update_r r spill H saved bits (false::bits) n)
    have h₁ : Trace (machine r spill) 1 _ t := by rw [← e₁]; exact Trace.single rfl
    have h₂ : Trace (machine r spill) 1 t (conf r spill saved h out restore (false::bits) n) := by
      rw [← e₂]; exact Trace.single rfl
    have ht := (h₁.append h₂).append (ih (false::bits))
    have he : List.replicate (n+1) false ++ bits = List.replicate n false ++ false::bits := by
      rw [List.replicate_add,List.append_assoc]; rfl
    rw [he,show 2*(n+1)+1 = 1+1+(2*n+1) by omega]
    exact ht

private theorem scan_pop (r spill : Fin Capture.tracks) (H : r ≠ spill) (saved : regState)
    (h : Head) (out : List Bool) (bits : List Bool) (n : ℕ) :
    let next := if bits.headD false then carry else writeOne
    Trace (machine r spill) 1 (conf r spill saved h out scan bits n)
      (conf r spill saved h out next bits.tail n) := by
  have he : (machine r spill).step (conf r spill saved h out scan bits n) =
      conf r spill saved h out (if bits.headD false then carry else writeOne) bits.tail n := by
    have h₀ : Function.update (pack r spill saved [] n) r [] = pack r spill saved [] n :=
      update_r r spill H saved [] [] n
    rcases bits with _|⟨(_|_),bs⟩ <;>
      simp only [Stacks.Machine.step,machine,conf,scan,pack_r r spill H,List.map_nil,List.map_cons,
        List.head?_nil,List.head?_cons,Mark.bit,List.headD_nil,List.headD_cons,if_false,if_true,
        Bool.false_eq_true,List.tail_nil,List.tail_cons,update_r r spill H,h₀]
  dsimp only
  rw [← he]
  exact Trace.single rfl

private theorem carry_push (r spill : Fin Capture.tracks) (saved : regState)
    (h : Head) (out : List Bool) (bits : List Bool) (n : ℕ) :
    Trace (machine r spill) 1 (conf r spill saved h out carry bits n)
      (conf r spill saved h out scan bits (n+1)) := by
  have he : (machine r spill).step (conf r spill saved h out carry bits n) =
      conf r spill saved h out scan bits (n+1) := by
    simp only [Stacks.Machine.step,machine,conf,carry,pack_spill,← List.replicate_succ,update_spill]
  rw [← he]
  exact Trace.single rfl

private theorem write_one (r spill : Fin Capture.tracks) (H : r ≠ spill) (saved : regState)
    (h : Head) (out : List Bool) (bits : List Bool) (n : ℕ) :
    Trace (machine r spill) (1+(2*n+1)) (conf r spill saved h out writeOne bits n)
      (conf r spill saved h out done (List.replicate n false ++ true::bits) 0) := by
  have he : (machine r spill).step (conf r spill saved h out writeOne bits n) =
      conf r spill saved h out restore (true::bits) n := by
    simp only [Stacks.Machine.step,machine,conf,writeOne,pack_r r spill H,← List.map_cons,update_r r spill H]
    exact congrArg (fun s => Stacks.State.mk restore h s out) (update_r r spill H saved bits (true::bits) n)
  have h₁ : Trace (machine r spill) 1 _ _ := Trace.single (s := conf r spill saved h out writeOne bits n) rfl
  rw [he] at h₁
  exact h₁.append (restore_trace r spill H saved h out (true::bits) n)

theorem increment_trace (r spill : Fin Capture.tracks) (H : r ≠ spill) (saved : regState)
    (h : Head) (out : List Bool) (bits : List Bool) (n : ℕ) :
    ∃ k ≤ 4*bits.length+2*n+3, Trace (machine r spill) k (conf r spill saved h out scan bits n)
      (conf r spill saved h out done (List.replicate n false ++ inc bits) 0) := by
  induction bits generalizing n with
  | nil =>
    refine ⟨1+(1+(2*n+1)),by simp; omega,?_⟩
    exact (scan_pop r spill H saved h out [] n).append (write_one r spill H saved h out [] n)
  | cons b bits ih =>
    cases b
    · refine ⟨1+(1+(2*n+1)),by simp; omega,?_⟩
      exact (scan_pop r spill H saved h out (false::bits) n).append (write_one r spill H saved h out bits n)
    · obtain ⟨k,hk,hK⟩ := ih (n+1)
      have h₁ := scan_pop r spill H saved h out (true::bits) n
      have h₂ := carry_push r spill saved h out bits n
      refine ⟨1+1+k,by simp only [List.length_cons]; omega,?_⟩
      have he : List.replicate (n+1) false ++ inc bits = List.replicate n false ++ inc (true::bits) := by
        rw [inc,List.replicate_add,List.append_assoc]; rfl
      rw [he] at hK
      exact (h₁.append h₂).append hK

theorem increment_clean (r spill : Fin Capture.tracks) (H : r ≠ spill) (saved : regState)
    (h : Head) (out : List Bool) (bits : List Bool) :
    ∃ k ≤ 4*bits.length+3, Trace (machine r spill) k (conf r spill saved h out scan bits 0)
      (conf r spill saved h out done (inc bits) 0) := by
  simpa only [Nat.mul_zero,Nat.add_zero,List.replicate,List.nil_append] using
    increment_trace r spill H saved h out bits 0

theorem increment_actual (r spill : Fin Capture.tracks) (H : r ≠ spill) (saved : regState)
    (h : Head) (out : List Bool) (bits : List Bool)
    (hr : saved r = bits.map Mark.bit) (hs : saved spill = []) :
    ∃ k ≤ 4*bits.length+3, Trace (machine r spill) k ⟨scan,h,saved,out⟩
      ⟨done,h,Function.update saved r ((inc bits).map Mark.bit),out⟩ := by
  obtain ⟨k,hk,hK⟩ := increment_clean r spill H saved h out bits
  have h₁ : pack r spill saved bits 0 = saved := by
    simp only [pack,← hr,List.replicate,← hs,Function.update_eq_self]
  have h₂ : pack r spill saved (inc bits) 0 = Function.update saved r ((inc bits).map Mark.bit) := by
    unfold pack
    rw [List.replicate,← hs]
    have he : (Function.update saved r ((inc bits).map Mark.bit)) spill = saved spill :=
      Function.update_noteq (Ne.symm H) ..
    rw [← he,Function.update_eq_self]
  exact ⟨k,hk,by simpa only [conf,h₁,h₂] using hK⟩

end Grid.GreedyRun.Increment
