import Grid.WriterRunRegister

/-! A bounded counted loop. The receiver's resident words remain live
both in the callback and while the loop counters are incremented. The
recursive continuation reuses the same two counter registers. -/
namespace Grid.WriterRun.Counter
open Grid.CircuitRun Program

def advance {w : ℕ} (u : LoopState w) : Program w (Option (LoopState w)) :=
  let one := RegLocal.word w 1
  bindOption (save [u.next,u.remaining] (ALU.add u.next one)) (fun i =>
    bindOption (save [i,u.remaining] (ALU.sub u.remaining one)) (fun j => .done (some ⟨i,j⟩)))

@[simp] theorem advance_value {w : ℕ} (u : LoopState w) :
    (advance u).value = CircuitRun.advance u := by
  simp only [advance, CircuitRun.advance, value_bindOption, value_save, ALU.add_value, ALU.sub_value,
    RegLocal.word_eq, Bind.bind]
  rfl

theorem advance_within {w : ℕ} (u : LoopState w) : Within (advance u) (5*w+1) := by
  apply bindOption_within
  · apply widen (save_within [u.next,u.remaining] (ALU.add_within u.next (RegLocal.word w 1)))
    simp
    omega
  · intro j _
    apply bindOption_within
    · apply widen (save_within [j,u.remaining] (ALU.sub_within u.remaining (RegLocal.word w 1)))
      simp
      omega
    · intro _ _
      exact widen (done_within _) (Nat.zero_le _)

def loop {σ : Type} {m w : ℕ} (keep : σ → List (Word w)) (f : σ → Fin m → Program w (Option σ))
    (hm : m < 2^w) :
    (j : ℕ) → (u : LoopState w) → j = u.remaining.value → u.next.value+j ≤ m → σ →
      Program w (Option σ)
  | 0, u, _, _, s => save (u.next::u.remaining::keep s) (.done (some s))
  | k+1, u, hu, h, s =>
    bindOption (save (u.next::u.remaining::keep s) (f s ⟨u.next.value,by omega⟩)) (fun s' =>
      (save (keep s') (advance u)).thenDo (fun res =>
        match res with
        | none => .done none
        | some v =>
          -- The return type can be checked on its two binary results.
          if hv : k = v.remaining.value ∧ v.next.value+k ≤ m then
            loop keep f hm k v hv.1 hv.2 s'
          else .done none))

theorem loop_value {σ : Type} {m w : ℕ} (keep : σ → List (Word w))
    (f : σ → Fin m → Program w (Option σ)) (hm : m < 2^w) (j : ℕ) (u : LoopState w)
    (hj : j = u.remaining.value) (hu : u.next.value+j ≤ m) (s : σ) :
    (loop keep f hm j u hj hu s).value =
      runLoop (fun s i => (f s i).value) hm j u hj hu s := by
  induction j generalizing u s with
  | zero => rfl
  | succ j ih =>
    rw [loop, value_bindOption, value_save, runLoop]
    cases (f s ⟨u.next.value,by omega⟩).value with
    | none => rfl
    | some s' =>
      simp only [Option.some_bind, value_then, value_save, advance_value]
      split
      · rename_i he
        have ha := advance_correct u (by omega) (by omega : u.next.value+u.remaining.value < 2^w)
        rw [ha] at he
        contradiction
      · rename_i v he
        have hs := advanced_state (by omega) (by omega : u.next.value+u.remaining.value < 2^w) he
        have hv : j = v.remaining.value ∧ v.next.value+j ≤ m := by omega
        rw [dif_pos hv]
        split
        · rename_i hn
          rw [he] at hn
          contradiction
        · rename_i v' hh
          have hv' := Option.some.inj (he.symm.trans hh)
          subst v'
          exact ih _ _ _ _

theorem loop_within {σ : Type} {m w : ℕ} (keep : σ → List (Word w))
    (f : σ → Fin m → Program w (Option σ)) (hm : m < 2^w) (j : ℕ) (u : LoopState w)
    (hj : j = u.remaining.value) (hu : u.next.value+j ≤ m) (s : σ) (r c : ℕ)
    (hr : ∀ s, (keep s).length ≤ r) (hf : ∀ s i, Within (f s i) c) :
    Within (loop keep f hm j u hj hu s) ((r+7)*w+c+1) := by
  induction j generalizing u s with
  | zero =>
    apply widen (save_within _ (done_within _))
    have he := Nat.mul_le_mul_right w (Nat.add_le_add_right (hr s) 2)
    simp only [List.length_cons, Nat.succ_eq_add_one, Nat.add_zero, Nat.add_mul, Nat.reduceMul] at he ⊢
    omega
  | succ j ih =>
    rw [loop]
    apply bindOption_within
    · apply widen (save_within _ (hf s _))
      have he := Nat.mul_le_mul_right w (Nat.add_le_add_right (hr s) 2)
      simp only [List.length_cons, Nat.succ_eq_add_one, Nat.add_mul, Nat.reduceMul] at he ⊢
      omega
    · intro t _
      apply then_within
      · apply widen (save_within _ (advance_within u))
        have he := Nat.mul_le_mul_right w (hr t)
        simp only [Nat.add_mul, Nat.reduceMul] at he ⊢
        omega
      · split
        · exact widen (done_within _) (Nat.zero_le _)
        · split
          · exact ih _ _ _ _
          · exact widen (done_within _) (Nat.zero_le _)

def over {σ : Type} {m w : ℕ} (keep : σ → List (Word w))
    (f : σ → Fin m → Program w (Option σ)) (hm : m < 2^w) (s : σ) : Program w (Option σ) :=
  loop keep f hm m ⟨RegLocal.word w 0,RegLocal.word w m⟩
    (RegLocal.word_value hm).symm (by rw [RegLocal.word_value (show 0 < 2^w by positivity)]; omega) s

@[simp] theorem over_value {σ : Type} {m w : ℕ} (keep : σ → List (Word w))
    (f : σ → Fin m → Program w (Option σ)) (hm : m < 2^w) (s : σ) :
    (over keep f hm s).value = wholeLoop (fun s i => (f s i).value) hm s := by
  simp only [over, loop_value, RegLocal.word_eq, wholeLoop]

private theorem run_absent {σ : Type} {m w : ℕ} (f : σ → Fin m → Option σ) (hm : m < 2^w)
    (j : ℕ) (u : LoopState w) (hj : j = u.remaining.value) (hu : u.next.value+j ≤ m) :
    (runLoop (fun s i => some (s.bind (fun a => f a i))) hm j u hj hu none).join = none := by
  induction j generalizing u with
  | zero => rfl
  | succ j ih =>
    rw [runLoop]
    dsimp only [Option.bind]
    split
    · rfl
    · exact ih _ _ _

private theorem run_join {σ : Type} {m w : ℕ} (f : σ → Fin m → Option σ) (hm : m < 2^w)
    (j : ℕ) (u : LoopState w) (hj : j = u.remaining.value) (hu : u.next.value+j ≤ m) (s : σ) :
    (runLoop (fun s i => some (s.bind (fun a => f a i))) hm j u hj hu (some s)).join =
      runLoop f hm j u hj hu s := by
  induction j generalizing u s with
  | zero => rfl
  | succ j ih =>
    rw [runLoop,runLoop]
    dsimp only [Option.bind]
    cases f s ⟨u.next.value,by omega⟩ with
    | none =>
      split
      · rfl
      · exact run_absent f hm _ _ _ _
    | some t =>
      split
      · rfl
      · exact ih _ _ _ t

theorem over_replay {σ : Type} {m w : ℕ} (keep : σ → List (Word w))
    (f : σ → Fin m → Program w (Option σ)) (hm : m < 2^w) (s : σ) :
    (over keep f hm s).value = WriterRun.over (fun s i => (f s i).value) hm s := by
  rw [over_value,WriterRun.over,wholeLoop,wholeLoop,run_join]

theorem over_within {σ : Type} {m w : ℕ} (keep : σ → List (Word w))
    (f : σ → Fin m → Program w (Option σ)) (hm : m < 2^w) (s : σ) (r c : ℕ)
    (hr : ∀ s, (keep s).length ≤ r) (hf : ∀ s i, Within (f s i) c) :
    Within (over keep f hm s) ((r+7)*w+c+1) :=
  loop_within keep f hm _ _ _ _ s r c hr hf

end Grid.WriterRun.Counter
