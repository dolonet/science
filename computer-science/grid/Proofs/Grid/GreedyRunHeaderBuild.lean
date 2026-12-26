import Grid.GreedyRunArity
import Grid.GreedyRunWordSize

/-! Convert the unary arity to its binary numeral, retaining the
unary word on a second track for the later frame loops. -/
namespace Grid.GreedyRun.HeaderBuild
open ApproxRun Control
open Capture (Memory tracks arity otherArity indexWord scratch)
open Stacks (Trace)

abbrev Label := Fin 3 ⊕ Increment.Label

def count : Label := Sum.inl 0
def store : Label := Sum.inl 1
def done : Label := Sum.inl 2

def machine : Stacks.Machine Label Mark tracks where
  start := count
  halt q := match q with | .inl q => q.val == 2 | _ => false
  command q i := match q with
    | .inl q => match q.val with
      | 0 => .pop arity (fun a => match a with | none => done | some _ => store)
      | 1 => .push otherArity .one (Sum.inr Increment.scan)
      | _ => .act done .stay none
    | .inr q => if (Increment.machine indexWord scratch).halt q then .act count .stay none
      else ((Increment.machine indexWord scratch).command q i).map Sum.inr

def mem (saved : Memory) (n p : ℕ) : Memory :=
  Increment.pack indexWord scratch
    (Function.update (Function.update saved arity (List.replicate n Mark.one))
      otherArity (List.replicate p Mark.one)) (Increment.numeral p) 0

def savedCounters (saved : Memory) (n p : ℕ) : Memory :=
  Function.update (Function.update saved arity (List.replicate n Mark.one))
    otherArity (List.replicate p Mark.one)

def conf (q : Label) (saved : Memory) (h : Head) (out : List Bool) (n p : ℕ) :
    Stacks.State Label Mark tracks := ⟨q,h,mem saved n p,out⟩

@[simp] theorem arity_mem (saved : Memory) (n p : ℕ) : mem saved n p arity = List.replicate n Mark.one := rfl
@[simp] theorem recovered_mem (saved : Memory) (n p : ℕ) : mem saved n p otherArity = List.replicate p Mark.one := rfl
@[simp] theorem index_mem (saved : Memory) (n p : ℕ) : mem saved n p indexWord = (Increment.numeral p).map Mark.bit := rfl
@[simp] theorem scratch_mem (saved : Memory) (n p : ℕ) : mem saved n p scratch = [] := rfl

theorem unchanged (saved : Memory) (n p : ℕ) (i : Fin tracks)
    (h₁ : i ≠ arity) (h₂ : i ≠ otherArity) (h₃ : i ≠ indexWord) (h₄ : i ≠ scratch) :
    mem saved n p i = saved i := by simp [mem,Increment.pack,Function.update,h₁,h₂,h₃,h₄]

def prepareBuffer (saved : Memory) (n p : ℕ) : Memory :=
  Increment.pack indexWord scratch (savedCounters saved n (p+1)) (Increment.numeral p) 0

private theorem reduce_arity (saved : Memory) (n p : ℕ) :
    Function.update (mem saved (n+1) p) arity (List.replicate n Mark.one) = mem saved n p := by
  funext i
  fin_cases i <;> rfl

private theorem bump_other (saved : Memory) (n p : ℕ) :
    Function.update (mem saved n p) otherArity (List.replicate (p+1) Mark.one) = prepareBuffer saved n p := by
  funext i
  fin_cases i <;> rfl

private theorem zero_pop (saved : Memory) (p : ℕ) : Function.update (mem saved 0 p) arity [] = mem saved 0 p := by
  have h : mem saved 0 p arity = [] := rfl
  rw [← h,Function.update_eq_self]

theorem build_trace (saved : Memory) (h : Head) (out : List Bool) (n p : ℕ) :
    ∃ k ≤ n*(4*(p+n)+6)+1,
      Trace machine k (conf count saved h out n p) (conf done saved h out 0 (p+n)) := by
  induction n generalizing p with
  | zero =>
    refine ⟨1,by omega,?_⟩
    have he : machine.step (conf count saved h out 0 p) = conf done saved h out 0 (p+0) := by
      simp [Stacks.Machine.step,machine,conf,count,zero_pop]
    rw [← he]; exact .single rfl
  | succ n ih =>
    let t := conf store saved h out n p
    let u : Stacks.State Label Mark tracks := ⟨Sum.inr Increment.scan,h,prepareBuffer saved n p,out⟩
    let v : Stacks.State Label Mark tracks := ⟨Sum.inr Increment.done,h,mem saved n (p+1),out⟩
    have e₁ : machine.step (conf count saved h out (n+1) p) = t := by
      simp only [Stacks.Machine.step,machine,conf,count,arity_mem,List.replicate_succ,List.head?_cons,
        List.tail_cons,reduce_arity,t]
    have e₂ : machine.step t = u := by
      simp only [Stacks.Machine.step,machine,conf,t,store,recovered_mem,← List.replicate_succ,bump_other,u]
    have h₁ : Trace machine 1 _ t := by rw [← e₁]; exact .single rfl
    have h₂ : Trace machine 1 t u := by rw [← e₂]; exact .single rfl
    obtain ⟨j,hj,hJ⟩ := Increment.increment_clean indexWord scratch (by decide) (savedCounters saved n (p+1))
      h out (Increment.numeral p)
    have h₃ : Trace machine j u v := by
      have hh := hJ.map machine Sum.inr (fun q i hq => by simp [machine,hq])
      simpa only [Stacks.State.map,Increment.conf,u,v,prepareBuffer,mem,savedCounters,Increment.numeral] using hh
    have h₄ : Trace machine 1 v (conf count saved h out n (p+1)) := .single rfl
    obtain ⟨k,hk,hK⟩ := ih (p+1)
    have he : p+1+n = p+(n+1) := by omega
    rw [he] at hk hK
    refine ⟨1+1+j+1+k,?_ ,((((h₁.append h₂).append h₃).append h₄).append hK)⟩
    have hlen := Arity.numeral_length p
    rw [Nat.succ_mul]
    omega

end Grid.GreedyRun.HeaderBuild
