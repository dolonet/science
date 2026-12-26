import Grid.GreedyRunFrameTail
import Grid.GreedyRunHeaderPrint

/-! A complete framed optimizer answer is consumed sequentially. Every
valid frame produces exactly one term and restores the literal counter. -/
namespace Grid.GreedyRun.FrameCode
open ApproxRun Complexity Complexity.Stream ScanDigits Control Pipeline.Binary
open Capture (Memory tracks arity otherArity indexWord tempWord raw scratch)
open Stacks (Trace)

def zeros (m : ℕ) := List.replicate (outputWidth m) false

def frameCap (m : ℕ) := m*(10*outputWidth m+17)+6*outputWidth m+13

private theorem zeros_value (n : ℕ) : value (List.replicate n false) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,value_cons,ih]

private theorem index_bound (m : ℕ) : m < 2^outputWidth m := by
  exact Nat.lt_log2_self

private theorem zero_mem (m : ℕ) : (zeros m).map Mark.bit = List.replicate (outputWidth m) Mark.zero := by
  rw [zeros,List.map_replicate]
  rfl

theorem frame_trace_payload (m : ℕ) (saved : Memory) (h : Head) (out : List Bool)
    (xs : List (Bool × Bool)) (starts rest : List Bool) (a b c d e f : Bool)
    (hx : xs.length = m) (hs : starts.length = m) :
    let data := a::b::(pairBits xs++c::d::e::f::(starts++rest))
    ∃ k ≤ frameCap m, Trace machine k (state start saved h out m 0 (zeros m) data)
      (state start saved h ((frontFrame m data).reverse++out) m 0 (zeros m) rest) := by
  let digits := zeros m
  let tail := c::d::e::f::(starts++rest)
  let data := a::b::(pairBits xs++tail)
  let body := (bodyBits (outputWidth m) 0 xs).reverse++out
  have hw : digits.length = outputWidth m := List.length_replicate ..
  have hv : value digits = 0 := zeros_value _
  have hn : value digits+xs.length < 2^outputWidth m := by
    simpa only [hv,hx,zero_add] using index_bound m
  have H₀ := skip_first saved h out m digits (pairBits xs++tail) a b
  obtain ⟨k,hk,lastDigits,hl,H₁⟩ := scan_pairs saved h out 0 (outputWidth m) digits tail xs hw hn
  simp only [hx,hv,zero_add] at hk H₁
  have H₂ := skip_four saved h body m lastDigits (starts++rest) c d e f
  have H₃ := restore_starts saved h body lastDigits starts rest 0
  simp only [hs,zero_add] at H₃
  have H₄ := reset_trace h (mem saved m 0 lastDigits rest) body (outputWidth m)
    (by simpa only [mem_index,List.length_map] using hl) (mem_temp ..)
  rw [← zero_mem,up_index] at H₄
  have hOut : (frontFrame m data).reverse++out = false::body := by
    simp only [frontFrame,data,List.drop_succ_cons,List.drop_zero,← hx,bodyBits_spec]
    simp only [hx,body,List.reverse_append,List.reverse_singleton,List.singleton_append,List.cons_append,List.nil_append]
  change ∃ j ≤ frameCap m, Trace machine j (state start saved h out m 0 digits data)
    (state start saved h ((frontFrame m data).reverse++out) m 0 digits rest)
  rw [hOut]
  refine ⟨_,?_ ,((((H₀.append H₁).append H₂).append H₃).append H₄)⟩
  unfold frameCap
  simp only [Nat.mul_add] at hk ⊢
  omega

private theorem split_pairs (n : ℕ) (bits : List Bool) (h : 2*n ≤ bits.length) :
    ∃ xs : List (Bool × Bool), xs.length = n ∧ bits = pairBits xs++bits.drop (2*n) := by
  induction n generalizing bits with
  | zero => exact ⟨[],rfl,rfl⟩
  | succ n ih =>
    cases bits with
    | nil => simp at h
    | cons a bits =>
      cases bits with
      | nil => simp at h; omega
      | cons b bits =>
        have hb : 2*n ≤ bits.length := by simp only [List.length_cons] at h; omega
        obtain ⟨xs,hx,he⟩ := ih bits hb
        refine ⟨(a,b)::xs,by simp [hx],?_⟩
        rw [show 2*(n+1) = ((2*n)+1)+1 by omega]
        simp only [List.drop_succ_cons,pairBits,List.cons_append,List.cons.injEq,true_and]
        exact he

theorem frame_trace (m : ℕ) (saved : Memory) (h : Head) (out front rest : List Bool)
    (H : front.length = frameSize (m+2)) :
    ∃ k ≤ frameCap m, Trace machine k (state start saved h out m 0 (zeros m) (front++rest))
      (state start saved h ((frontFrame m (front++rest)).reverse++out) m 0 (zeros m) rest) := by
  simp only [frameSize] at H
  rcases front with _|⟨a,_|⟨b,body⟩⟩
  all_goals simp only [List.length_nil,List.length_cons] at H
  · omega
  · omega
  have hb : 2*m ≤ body.length := by omega
  obtain ⟨xs,hx,he⟩ := split_pairs m body hb
  let tail := body.drop (2*m)
  have ht : tail.length = m+4 := by simp only [tail,List.length_drop]; omega
  rcases eTail : tail with _|⟨c,_|⟨d,_|⟨e,_|⟨f,starts⟩⟩⟩⟩
  all_goals simp only [eTail,List.length_nil,List.length_cons] at ht
  all_goals try omega
  have hs : starts.length = m := by omega
  change body = pairBits xs++tail at he
  rw [he,eTail]
  simpa only [List.cons_append,List.append_assoc] using
    frame_trace_payload m saved h out xs starts rest a b c d e f hx hs

theorem frames_trace (m n : ℕ) (saved : Memory) (h : Head) (out bits : List Bool)
    (H : bits.length = n*frameSize (m+2)) :
    ∃ k ≤ n*frameCap m+1, Trace machine k (state start saved h out m 0 (zeros m) bits)
      (state done saved h ((streamFrames m n bits).reverse++out) m 0 (zeros m) []) := by
  induction n generalizing bits out with
  | zero =>
    have hb : bits = [] := List.length_eq_zero.mp (by simpa only [Nat.zero_mul] using H)
    subst bits
    refine ⟨1,by omega,?_⟩
    have e : machine.step (state start saved h out m 0 (zeros m) []) =
        state done saved h out m 0 (zeros m) [] := by
      have HR := up_raw saved m 0 (zeros m) [] []
      simp only [Stacks.Machine.step,machine,state,start,pc,config,mem_raw,List.map_nil,List.head?_nil,List.tail_nil]
      exact congrArg (fun s => Stacks.State.mk done h s out) HR
    simp only [streamFrames,List.reverse_nil,List.nil_append]
    rw [← e]
    exact .single rfl
  | succ n ih =>
    let w := frameSize (m+2)
    let front := bits.take w
    let rest := bits.drop w
    have he : front++rest = bits := List.take_append_drop w bits
    have hlen : bits.length = n*w+w := by simpa only [w,Nat.succ_mul] using H
    have hw : w ≤ bits.length := by rw [hlen]; exact Nat.le_add_left ..
    have hfront : front.length = w := by simp only [front,List.length_take,min_eq_left hw]
    have hrest : rest.length = n*w := by simp only [rest,List.length_drop,hlen,Nat.add_sub_cancel]
    obtain ⟨j,hj,H₁⟩ := frame_trace m saved h out front rest hfront
    rw [he] at H₁
    obtain ⟨l,hl,H₂⟩ := ih ((frontFrame m bits).reverse++out) rest hrest
    refine ⟨j+l,by rw [Nat.succ_mul]; omega,?_⟩
    simpa only [streamFrames,rest,w,List.reverse_append,List.append_assoc] using H₁.append H₂

theorem mem_prepared (saved : Memory) (m : ℕ) (bits : List Bool)
    (H : HeaderPrint.Prepared saved m bits) : mem saved m 0 (zeros m) bits = saved := by
  rcases H with ⟨ha,hr,hi,ht,hs,hb⟩
  have ua : Function.update saved arity (List.replicate m Mark.one) = saved := by
    rw [← ha,Function.update_eq_self]
  have ub : Function.update saved otherArity (List.replicate 0 Mark.one) = saved := by
    change Function.update saved otherArity [] = saved
    rw [← hb,Function.update_eq_self]
  have ur : Function.update saved raw (bits.map Mark.bit) = saved := by
    rw [← hr,Function.update_eq_self]
  have ui : Function.update saved indexWord ((zeros m).map Mark.bit) = saved := by
    rw [zero_mem,← hi,Function.update_eq_self]
  have ut : Function.update saved tempWord [] = saved := by rw [← ht,Function.update_eq_self]
  have us : Function.update saved scratch [] = saved := by rw [← hs,Function.update_eq_self]
  simp only [mem,ua,ub,ur,ui,ut,us]

end Grid.GreedyRun.FrameCode
