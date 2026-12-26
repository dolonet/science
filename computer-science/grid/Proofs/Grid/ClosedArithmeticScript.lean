import Grid.ClosedGraphArithmetic

/-! Straight-line arithmetic in the closed graph and circuit programs.
The relation ignores only the reserved arithmetic scratch tapes. -/
namespace Grid.Closed.Graph
open Register Code Macro

def mathScratch : List Slot := [84,85,87,88,90]

def MainEq (physical model : Values 96) : Prop :=
  ∀ j, j ∉ mathScratch → physical j = model j

inductive Assign where
  | literal (dst : Slot) (value : ℕ)
  | zero (dst : Slot)
  | copy (dst src : Slot)
  | up (dst : Slot)
  | down (dst : Slot)
  | plus (dst src : Slot)
  | minus (dst src : Slot)
  | times (dst left right : Slot)
  | power (dst base exponent : Slot)

namespace Assign

def target : Assign → Slot
  | .literal d _ | .zero d | .copy d _ | .up d | .down d | .plus d _ | .minus d _ | .times d _ _ | .power d _ _ => d

def addresses : Assign → List Slot
  | .literal d _ | .zero d | .up d | .down d => [d]
  | .copy d a | .plus d a | .minus d a => [d,a]
  | .times d a b | .power d a b => [d,a,b]

def safe (c : Assign) : Prop := ∀ j ∈ c.addresses, j ∉ mathScratch

def value (v : Values 96) : Assign → ℕ
  | .literal _ n => n
  | .zero _ => 0
  | .copy _ s => v s
  | .up d => v d+1
  | .down d => v d-1
  | .plus d s => v d+v s
  | .minus d s => v d-v s
  | .times _ a b => v a*v b
  | .power _ a b => v a^v b

def model (v : Values 96) (c : Assign) : Values 96 := Function.update v c.target (c.value v)

def command : Assign → Program
  | .literal d n => install d n
  | .zero d => erase d
  | .copy d a => cp d a
  | .up d => inc d
  | .down d => dec d
  | .plus d a => add d a
  | .minus d a => sub d a
  | .times d a b => mul d a b
  | .power d a b => pow d a b

private theorem update_eq {v u : Values 96} {i : Slot} {n : ℕ}
    (hi : u i = n) (h : ∀ j, j ≠ i → j ∉ mathScratch → u j = v j) :
    MainEq u (Function.update v i n) := by
  intro j hj
  by_cases he : j = i
  · subst j; simpa using hi
  · simpa only [Function.update_noteq he] using h j he hj

private theorem notScratch (j : Slot) (h : j ∉ mathScratch) :
    j ≠ 84 ∧ j ≠ 85 ∧ j ≠ 87 ∧ j ≠ 88 ∧ j ≠ 90 := by
  simpa only [mathScratch,List.mem_cons,List.not_mem_nil,or_false,not_or] using h

private theorem powerFresh {d : Slot} (hd : d ∉ mathScratch) : Function.Injective (powerSlots d) := by
  have H := notScratch d hd
  intro i j h
  have h5 : (![d,84,85,87,88,90] : Fin 6 → Slot) 5 = 90 := rfl
  fin_cases i <;> fin_cases j <;> simp [powerSlots,h5] at h ⊢ <;> tauto

theorem sameValue (c : Assign) (h : c.safe) {v u : Values 96} (he : MainEq v u) :
    c.value v = c.value u := by
  have hK (j : Slot) (hj : j ∈ c.addresses) := he j (h j hj)
  cases c <;> simp only [Assign.value]
  all_goals first
    | rfl
    | apply hK
      simp [Assign.addresses]
    | congr 1 <;> apply hK <;> simp [Assign.addresses]

theorem changes (input : Tape) (w : ℕ) (v : Values 96) (hv : Fits v w) (hw : 0 < w)
    (c : Assign) (h : c.safe) (hf : c.value v < 2^w) :
    ∃ u, Fits u w ∧ MainEq u (c.model v) ∧ Changes c.command input w v [] u := by
  cases c with
  | literal d n =>
    exact ⟨_,updates_fit hv d _ hf,fun _ _ => rfl,install_changes input w v d n hf⟩
  | zero d =>
    exact ⟨_,updates_fit hv d _ (Nat.two_pow_pos w),fun _ _ => rfl,erase_changes input w v d⟩
  | copy d s =>
    exact ⟨_,updates_fit hv d _ hf,fun _ _ => rfl,cp_changes input w v d s⟩
  | up d =>
    exact ⟨_,updates_fit hv d _ hf,fun _ _ => rfl,inc_changes input w v hv d hf⟩
  | down d =>
    exact ⟨_,updates_fit hv d _ hf,fun _ _ => rfl,dec_changes input w v hv d⟩
  | plus d s =>
    have hd := (notScratch d (h d (by simp [addresses]))).2.2.2.2
    have hs := (notScratch s (h s (by simp [addresses]))).2.2.2.2
    refine ⟨_,updates_fit (updates_fit hv d _ hf) 90 0 (Nat.two_pow_pos w),?_,
      addFrom_changes input w v hv hd hs hf⟩
    intro j hj; simp [model,target,value,Function.update_noteq (notScratch j hj).2.2.2.2]
  | minus d s =>
    have hd := (notScratch d (h d (by simp [addresses]))).2.2.2.2
    have hs := (notScratch s (h s (by simp [addresses]))).2.2.2.2
    refine ⟨_,updates_fit (updates_fit hv d _ hf) 90 0 (Nat.two_pow_pos w),?_,
      subFrom_changes input w v hv hd hs⟩
    intro j hj; simp [model,target,value,Function.update_noteq (notScratch j hj).2.2.2.2]
  | times d a b =>
    have hd := notScratch d (h d (by simp [addresses]))
    have ha := notScratch a (h a (by simp [addresses]))
    have hb := notScratch b (h b (by simp [addresses]))
    obtain ⟨u,hu,huv,huK,huE⟩ := times_changes input w v hv (dst:=d) (lhs:=a) (rhs:=b)
      (saved:=87) (count:=88) (scratch:=90) hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2
      (by decide) (by decide) (by decide) ha.2.2.1 hb.2.2.2.1 hb.2.2.1 hf
    exact ⟨u,hu,update_eq huv (fun j hj hS => huK j hj (notScratch j hS).2.2.1
      (notScratch j hS).2.2.2.1 (notScratch j hS).2.2.2.2),huE⟩
  | power d a b =>
    have hd := powerFresh (h d (by simp [addresses]))
    have ha := notScratch a (h a (by simp [addresses]))
    have hb := notScratch b (h b (by simp [addresses]))
    obtain ⟨u,hu,huv,huK,huE⟩ := pow_changes input w v hv hw (i:=d) (a:=a) (b:=b) hd ha.1 hb.2.1 hb.1 hf
    exact ⟨u,hu,update_eq huv (fun j hj hS => huK j (by
      have hh := notScratch j hS
      intro i
      fin_cases i
      · exact hj
      · exact hh.1
      · exact hh.2.1
      · exact hh.2.2.1
      · exact hh.2.2.2.1
      · exact hh.2.2.2.2)),huE⟩

end Assign

end Grid.Closed.Graph
