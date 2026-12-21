import BlockSpec

namespace Andreev.Unroll

variable {A : Type}

/-- Move relative addresses into a block that starts at `offset`. -/
private def shift {j k : ℕ} (i : Instruction A j) (offset : ℕ)
    (room : offset + j ≤ k) : Instruction A k :=
  match i with
  | .constant b => .constant b
  | .port a => .port a
  | .binary l r op =>
    .binary ⟨offset + l.val, by omega⟩ ⟨offset + r.val, by omega⟩ op

private theorem eval_shift {j k : ℕ} (i : Instruction A j) (offset : ℕ)
    (room : offset + j ≤ k) (u : A → Bool) (v : ℕ → Bool) :
    (shift i offset room).eval u v = i.eval u (fun t => v (offset + t)) := by
  cases i <;> rfl

/-- Concatenate the true and false branches, then read the selector and
use three binary gates to combine the branch outputs. -/
private def mux {g : ℕ} (hg : 0 < g) (yes no : Block A g) (a : A) :
    Block A (g + g + 4) := fun i =>
  if h : i.val < g then
    yes ⟨i.val, h⟩
  else if h : i.val < g + g then
    shift (no ⟨i.val - g, by omega⟩) g (by
      change g + (i.val - g) ≤ i.val
      omega)
  else if h : i.val = g + g then
    .port a
  else if h : i.val = g + g + 1 then
    .binary ⟨g + g, by omega⟩ ⟨g - 1, by omega⟩ (· && ·)
  else if h : i.val = g + g + 2 then
    .binary ⟨g + g, by omega⟩ ⟨g + (g - 1), by omega⟩ (fun test bit => !test && bit)
  else
    .binary ⟨g + g + 1, by omega⟩ ⟨g + g + 2, by omega⟩ (· || ·)

private theorem realizes_mux {g : ℕ} {yes no : Block A g}
    {fyes fno : (A → Bool) → Bool} (hg : 0 < g)
    (hy : Realizes yes fyes) (hn : Realizes no fno) (a : A) :
    Realizes (mux hg yes no a) (fun u => if u a then fyes u else fno u) := by
  intro u v hv
  have yesOut : v (g - 1) = fyes u := by
    apply hy u v
    intro i
    simpa [mux, i.isLt] using hv ⟨i.val, by omega⟩
  have noOut : v (g + (g - 1)) = fno u := by
    apply hn u (fun t => v (g + t))
    intro i
    have pastYes : ¬g + i.val < g := by omega
    have beforeEnd : g + i.val < g + g := by omega
    have unshift : g + i.val - g = i.val := by omega
    let index : Fin g := ⟨g + i.val - g, by omega⟩
    have sameIndex : index = i := Fin.ext unshift
    calc
      v (g + i.val) = (no index).eval u (fun t => v (g + t)) := by
        simpa only [mux, Fin.val_mk, dif_neg pastYes, dif_pos beforeEnd, eval_shift]
          using hv ⟨g + i.val, by omega⟩
      _ = _ := congrArg (fun j => (no j).eval u (fun t => v (g + t))) sameIndex
  have testOut : v (g + g) = u a := by
    simpa (disch := omega) [mux, Instruction.eval] using hv ⟨g + g, by omega⟩
  have yesGate : v (g + g + 1) = (u a && fyes u) := by
    have pastYes : ¬g + g + 1 < g := by omega
    simpa (disch := omega) [mux, pastYes, Instruction.eval, testOut, yesOut] using
      hv ⟨g + g + 1, by omega⟩
  have noGate : v (g + g + 2) = (!u a && fno u) := by
    have pastYes : ¬g + g + 2 < g := by omega
    simpa (disch := omega) [mux, pastYes, Instruction.eval, testOut, noOut] using
      hv ⟨g + g + 2, by omega⟩
  have out : v (g + g + 3) = ((u a && fyes u) || (!u a && fno u)) := by
    have pastYes : ¬g + g + 3 < g := by omega
    simpa (disch := omega) [mux, pastYes, Instruction.eval, yesGate, noGate] using
      hv ⟨g + g + 3, by omega⟩
  change v (g + g + 3) = _
  rw [out]
  cases h : u a <;> simp [h]

private def DependsOn (ports : List A) (f : (A → Bool) → Bool) : Prop :=
  ∀ u v, (∀ a ∈ ports, u a = v a) → f u = f v

private def fixPort [DecidableEq A] (a : A) (b : Bool) (f : (A → Bool) → Bool) :
    (A → Bool) → Bool :=
  fun u => f (fun x => if x = a then b else u x)

private theorem truthBlocksOn [DecidableEq A] (ports : List A) :
    ∃ (g : ℕ) (B : ((A → Bool) → Bool) → Block A g),
      0 < g ∧ ∀ f, DependsOn ports f → Realizes (B f) f := by
  induction ports with
  | nil =>
    refine ⟨1, fun f _ => .constant (f (fun _ => false)), by decide, ?_⟩
    intro f hf u v hv
    have h := hv ⟨0, by decide⟩
    change v 0 = f (fun _ => false) at h
    change v 0 = f u
    rw [h]
    exact hf _ _ (by simp)
  | cons a ports ih =>
    obtain ⟨g, B, hg, hB⟩ := ih
    refine ⟨g + g + 4, fun f => mux hg (B (fixPort a true f)) (B (fixPort a false f)) a,
      by omega, ?_⟩
    intro f hf
    have hfix (b : Bool) : DependsOn ports (fixPort a b f) := by
      intro u v huv
      apply hf
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · simp
      · by_cases heq : x = a
        · simp [heq]
        · simp [heq, huv x hx]
    intro u v hv
    rw [realizes_mux hg (hB _ (hfix true)) (hB _ (hfix false)) a u v hv]
    have same : (fun x => if x = a then u a else u x) = u := by
      funext x
      by_cases heq : x = a <;> simp [heq]
    have fixed (b : Bool) (hb : u a = b) : fixPort a b f u = f u := by
      rw [← hb]
      exact congrArg f same
    cases h : u a <;> simp [h, fixed _ h]

/-- Every truth table on a finite alphabet has a block of the same
positive length, determined by the alphabet. -/
theorem truthBlocks (A : Type) [Fintype A] :
    ∃ (g : ℕ) (B : ((A → Bool) → Bool) → Block A g),
      0 < g ∧ ∀ f, Realizes (B f) f := by
  classical
  obtain ⟨g, B, hg, hB⟩ := truthBlocksOn (Finset.univ : Finset A).toList
  refine ⟨g, B, hg, fun f => hB f ?_⟩
  intro u v huv
  have same : u = v := funext (fun a => huv a (by simp))
  rw [same]

set_option linter.hashCommand false in
#print axioms truthBlocks

end Andreev.Unroll
