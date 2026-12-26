import Grid.GreedyRunSmallCode
import Grid.GreedyRunVirtualView

/-! The finite catalogue is a fixed controller. It scans the short
input backwards, then emits the selected answer a bit at a time.
The stored input and answer both range over fixed finite types. -/
namespace Grid.GreedyRun.Small
open ApproxRun Control
open Capture (Memory tracks)
open Stacks (Trace)

abbrev Label (n : ℕ) (C : Catalogue) := (Word n ⊕ Word (tableVolume C)) ⊕ Unit

def read (x : Word n) : Label n C := .inl (.inl x)
def emit (x : Word (tableVolume C)) : Label n C := .inl (.inr x)
def done : Label n C := .inr ()

def select (n : ℕ) (C : Catalogue) (a : Word n) : Label n C :=
  let b := wordRead n a.val
  match (lookup b C).1 with
  | none => done
  | some out =>
    if h : out.length ≤ tableVolume C then emit (pack (tableVolume C) out h)
    else done

def machine (n : ℕ) (C : Catalogue) : Stacks.Machine (Label n C) Mark tracks where
  start := read (nilWord n)
  halt q := q.isRight
  command q i := match q with
    | .inl (.inl a) =>
      match i with
      | .blank => .act (select n C a) .stay none
      | .zero => match pushWord a false with
        | none => .act done .stay none
        | some a' => .act (read a') .left none
      | .one => match pushWord a true with
        | none => .act done .stay none
        | some a' => .act (read a') .left none
    | .inl (.inr a) =>
      match popWord a with
      | none => .act done .stay none
      | some (b,a') => .act (emit a') .stay (some b)
    | .inr _ => .act done .stay none

def config (q : Label n C) (h : Head) (mem : Memory) (out : List Bool) :
    Stacks.State (Label n C) Mark tracks := ⟨q,h,mem,out⟩

theorem emit_trace (n : ℕ) (C : Catalogue) (h : Head) (mem : Memory)
    (out bits : List Bool) (H : bits.length ≤ tableVolume C) :
    Trace (machine n C) (bits.length+1) (config (emit (pack (tableVolume C) bits H)) h mem out)
      (config done h mem (bits.reverse++out)) := by
  induction bits generalizing out with
  | nil => exact .single rfl
  | cons b bs ih =>
    have H' : bs.length ≤ tableVolume C := by simp only [List.length_cons] at H; omega
    let s := config (emit (C:=C) (n:=n) (pack (tableVolume C) (b::bs) H)) h mem out
    let t := config (emit (C:=C) (n:=n) (pack (tableVolume C) bs H')) h mem (b::out)
    have E : (machine n C).step s = t := by
      simp only [s,t,config,emit,Stacks.Machine.step,machine,pop_packed,Head.move,Config.push]
    change Trace (machine n C) ((bs.length+1)+1) s (config done h mem ((b::bs).reverse++out))
    apply Trace.cons (M:=machine n C) (s:=s) rfl
    rw [E]
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using ih (b::out) H'

private theorem last_read (pre : List Bool) (b : Bool) (suffix : List Bool)
    (h : Head) (V : Virtual.View (pre++[b]++suffix) (pre.length:ℤ) h) :
    h.cell = Mark.bit b := by
  have hn : ¬ (pre.length:ℤ) < 0 := by omega
  rw [V.current,Virtual.readAt,if_neg hn,Int.toNat_ofNat,List.append_assoc,
    List.get?_append_right (le_refl _),Nat.sub_self,List.singleton_append,List.get?_cons_zero]
  rfl

theorem read_trace (n : ℕ) (C : Catalogue) (mem : Memory) (out bits answer : List Bool)
    (Hanswer : (lookup bits C).1 = some answer) (pre post : List Bool) (h : Head)
    (E : pre++post = bits) (HN : bits.length ≤ n)
    (V : Virtual.View bits ((pre.length:ℤ)-1) h) :
    ∃ h', Trace (machine n C) (pre.length+1)
      (config (read (pack n post (by rw [← E,List.length_append] at HN; omega))) h mem out)
      (config (emit (pack (tableVolume C) answer (lookup_size C bits answer Hanswer))) h' mem out) := by
  induction pre using List.reverseRecOn generalizing post h with
  | nil =>
    have hblank : h.cell = Mark.blank := by
      rw [V.current,Virtual.readAt]
      simp
    have HN' : post.length ≤ n := by simpa only [← E,List.nil_append] using HN
    have Eq : post = bits := by simpa only [List.nil_append] using E
    let s := config (read (C:=C) (pack n post HN')) h mem out
    let t := config (emit (n:=n) (pack (tableVolume C) answer (lookup_size C bits answer Hanswer))) h mem out
    have heval : (pack n bits HN).val = wordCode bits := rfl
    have Hsize := lookup_size C bits answer Hanswer
    have he : (machine n C).step s = t := by
      simp only [s,t,config,read,Stacks.Machine.step,machine,hblank,select,Eq,Head.move,Config.push]
      simp only [heval,read_code bits n HN,Hanswer,dif_pos Hsize]
    refine ⟨h,?_⟩
    change Trace (machine n C) 1 s t
    rw [← he]
    exact .single rfl
  | append_singleton pre b ih =>
    have Hp : (b::post).length ≤ n := by rw [← E,List.length_append,List.length_append] at HN; simp only [List.length_cons,List.length_nil] at *; omega
    have E' : pre++(b::post) = bits := by simpa only [List.append_assoc,List.singleton_append] using E
    have VC : Virtual.View bits (pre.length:ℤ) h := by simpa using V
    have hcell := last_read pre b post h (E.symm ▸ VC)
    have VL : Virtual.View bits ((pre.length:ℤ)-1) (h.move .left) := by
      simpa only [Virtual.offset,sub_eq_add_neg] using VC.move .left
    obtain ⟨h',T⟩ := ih (b::post) (h.move .left) E' VL
    let s := config (read (C:=C) (pack n post (by simp only [List.length_cons] at Hp; omega))) h mem out
    let t := config (read (C:=C) (pack n (b::post) Hp)) (h.move .left) mem out
    have he : (machine n C).step s = t := by
      have Hpush := push_packed n post b Hp
      cases b <;> simp only [s,t,config,read,Stacks.Machine.step,machine,hcell,Mark.bit,Hpush,Config.push]
    refine ⟨h',?_⟩
    rw [show (pre++[b]).length+1 = (pre.length+1)+1 by simp]
    apply Trace.cons (M:=machine n C) (s:=s) rfl
    rwa [he]

theorem small_trace (n : ℕ) (C : Catalogue) (bits answer : List Bool) (h : Head) (mem : Memory)
    (Hanswer : (lookup bits C).1 = some answer) (HN : bits.length ≤ n)
    (V : Virtual.View bits ((bits.length:ℤ)-1) h) :
    ∃ k ≤ n+tableVolume C+2, ∃ h', Trace (machine n C) k
      (config ((machine n C).start) h mem []) (config done h' mem answer.reverse) := by
  obtain ⟨h',H₁⟩ := read_trace n C mem [] bits answer Hanswer bits [] h (List.append_nil _) HN V
  have H₂ := emit_trace n C h' mem [] answer (lookup_size C bits answer Hanswer)
  rw [List.append_nil] at H₂
  refine ⟨_,?_ ,h',H₁.append H₂⟩
  have he := lookup_size C bits answer Hanswer
  omega

end Grid.GreedyRun.Small
