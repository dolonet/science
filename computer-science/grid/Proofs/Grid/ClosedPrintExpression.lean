import Grid.ClosedDirectory

/-! Signed record expressions are executed using a fixed set of work
tapes. Only the reserved slots at the current expression depth may
be clobbered, even when the right operand is evaluated recursively. -/
namespace Grid.Closed.Graph
open Register Code Macro Complexity.Stream

def expressionHeight : Complexity.Stream.Expr → ℕ
  | .plus x y => max (expressionHeight x) (expressionHeight y)+1
  | _ => 0

def PrintKeep (depth : ℕ) (j : Slot) : Prop :=
  j.val < 57+depth ∨ (81 ≤ j.val ∧ j ≠ 90)

abbrev DataSlots := Reg → Slot

private theorem covers_deeper {depth j : ℕ} (h : j < 57+depth) : j < 57+(depth+1) := by omega

private theorem print_mono {depth : ℕ} {j : Slot} (h : PrintKeep depth j) : PrintKeep (depth+1) j :=
  h.imp covers_deeper id

private theorem saved_source {depth : ℕ} {i j : Slot} (hi : i.val < 54) (hj : 54 ≤ j.val) :
    PrintKeep depth i ∧ i ≠ j := by
  refine ⟨Or.inl (by omega),fun e => ?_⟩
  subst j
  omega

private theorem dst_not_scratch {d : ℕ} {j : Slot} (hj : j.val < 57+d) (hD : d ≤ 24) : j ≠ 90 := by
  intro e; subst j
  change (90 : ℕ) < _ at hj
  omega

private theorem keep_not_scratch {d : ℕ} {j : Slot} (hj : PrintKeep d j) (hD : d ≤ 24) : j ≠ 90 :=
  hj.elim (fun h => dst_not_scratch h hD) And.right

theorem expression_changes (input : Grid.Closed.Tape) (w : ℕ)
    (f : DataSlots) (hf : ∀ r, (f r).val < 54) (e : Complexity.Stream.Expr)
    (d : ℕ) (dst : Slot) (hD : d+expressionHeight e ≤ 24) (hLow : 54 ≤ dst.val) (hHigh : dst.val < 57+d)
    (v : Values 96) (hv : Fits v w) (hF : e.largest (v ∘ f) < 2^w) :
    ∃ z, Fits z w ∧ z dst = e.eval (v ∘ f) ∧
      (∀ j, PrintKeep d j → j ≠ dst → z j = v j) ∧
      Changes (Print.expression printer f e d dst) input w v [] z := by
  induction e generalizing d dst v with
  | zero =>
    exact ⟨_,updates_fit hv dst 0 hF,by simp [Expr.eval],fun j _ h => by simp [h],
      install_changes input w v dst 0 hF⟩
  | one =>
    exact ⟨_,updates_fit hv dst 1 hF,by simp [Expr.eval],fun j _ h => by simp [h],
      install_changes input w v dst 1 hF⟩
  | read r =>
    have hne := (saved_source (depth:=d) (hf r) hLow).2
    exact ⟨_,updates_fit hv dst (v (f r)) (hv (f r)),by simp [Expr.eval],
      fun j _ h => by simp [h],copy_changes input w v hne⟩
  | plus x y xh yh =>
    simp only [expressionHeight,Nat.add_assoc] at hD
    simp only [Expr.largest,max_lt_iff] at hF
    have hu : d+1+expressionHeight x ≤ 24 := by
      have := le_max_left (expressionHeight x) (expressionHeight y)
      omega
    have hv' : d+1+expressionHeight y ≤ 24 := by
      have := le_max_right (expressionHeight x) (expressionHeight y)
      omega
    let j := printer.exprStack d
    have hj : j.val = 57+d := by
      change 57+d%24 = 57+d
      rw [Nat.mod_eq_of_lt (by omega)]
    have hjLow : 54 ≤ j.val := by rw [hj]; omega
    have hjHigh : j.val < 57+(d+1) := by rw [hj]; omega
    have hne : dst ≠ j := fun z => by rw [z,hj] at hHigh; omega
    obtain ⟨a,ha,haX,haK,haE⟩ := xh (d+1) dst hu hLow (covers_deeper hHigh) v hv hF.1.1
    have haSaved : a ∘ f = v ∘ f := by
      funext r
      exact haK (f r) (saved_source (depth:=d+1) (hf r) hLow).1 (saved_source (depth:=d+1) (hf r) hLow).2
    obtain ⟨b,hb,hbY,hbK,hbE⟩ := yh (d+1) j hv' hjLow hjHigh a ha (by rw [haSaved]; exact hF.1.2)
    have hbX : b dst = x.eval (v ∘ f) := (hbK dst (Or.inl (covers_deeper hHigh)) hne).trans haX
    rw [haSaved] at hbY
    have hsum : b dst+b j < 2^w := by rw [hbX,hbY]; exact hF.2
    have hd0 : dst ≠ 90 := dst_not_scratch hHigh (by omega)
    have hj0 : j ≠ 90 := dst_not_scratch hjHigh (by omega)
    let c := Function.update (Function.update b dst (b dst+b j)) 90 0
    have hc := updates_fit (updates_fit hb dst _ hsum) 90 0 (Nat.two_pow_pos w)
    have hcE := addFrom_changes input w b hb (i:=dst) (j:=j) (k:=90) hd0 hj0 hsum
    refine ⟨c,hc,by simp [c,hd0,hbX,hbY,Expr.eval],?_,haE.seq (hbE.seq hcE)⟩
    intro k hk hk'
    have hKj : k ≠ j := by
      intro he; subst k
      rcases hk with h | ⟨h,_⟩ <;> rw [hj] at h <;> omega
    have hk0 := keep_not_scratch hk (by omega)
    simpa [c,hk0,hk'] using (hbK k (print_mono hk) hKj).trans (haK k (print_mono hk) hk')

end Grid.Closed.Graph
