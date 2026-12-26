import Grid.CircuitRunSpace

/-! Operational outer-loop transitions. The bit sink is an external
parameter. The relation records the actual recursive calls in the
executable loop without allocating a trace during execution. -/
namespace Grid.CircuitRun
open Grid.TimeCircuit Grid.Complexity.CookTableau Grid.Complexity.Guard Grid.Complexity.Stream

structure RunFrame (σ : Type) (m w : ℕ) where
  loop : LoopState w
  fuel : ℕ
  synchronized : fuel = loop.remaining.value
  inRange : loop.next.value + fuel ≤ m
  sink : σ

def startFrame {σ : Type} {m w : ℕ} (hm : m < 2^w) (s : σ) : RunFrame σ m w :=
  ⟨⟨Word.ofNat w 0, Word.ofNat w m⟩,m,(Word.ofNat_value hm).symm,
    by simp [Word.ofNat_value (show 0 < 2^w by positivity)],s⟩

def tickFrame {σ : Type} {m w : ℕ} (f : σ → Fin m → Option σ) (hm : m < 2^w)
    (u : RunFrame σ m w) : Option (RunFrame σ m w) :=
  match hf : u.fuel with
  | 0 => none
  | j+1 => do
    have hu := u.inRange
    let out ← f u.sink ⟨u.loop.next.value,by omega⟩
    have hn : u.loop.next.value+1 < 2^w := by omega
    have hj : j < 2^w := by omega
    let v : LoopState w := ⟨Word.ofNat w (u.loop.next.value+1),Word.ofNat w j⟩
    have hq : v.next.value+j ≤ m := by
      change (Word.ofNat w (u.loop.next.value+1)).value+j ≤ m
      rw [Word.ofNat_value hn]
      omega
    some ⟨v,j,(Word.ofNat_value hj).symm,hq,out⟩

def runFrame {σ : Type} {m w : ℕ} (f : σ → Fin m → Option σ) (hm : m < 2^w)
    (u : RunFrame σ m w) : Option σ :=
  runLoop f hm u.fuel u.loop u.synchronized u.inRange u.sink

theorem tickFrame_exact {σ : Type} {m w : ℕ} (f : σ → Fin m → Option σ)
    (hm : m < 2^w) (u : RunFrame σ m w) :
    runFrame f hm u =
      if u.fuel = 0 then some u.sink else (tickFrame f hm u).bind (runFrame f hm) := by
  obtain ⟨l,k,hk,hr,s⟩ := u
  cases k with
  | zero => rfl
  | succ k =>
    unfold runFrame
    rw [runLoop]
    dsimp only [tickFrame]
    simp only [Nat.succ_ne_zero, if_false]
    cases f s ⟨l.next.value, by omega⟩ with
    | none => rfl
    | some out =>
      dsimp only [Bind.bind, Option.bind]
      split
      · rename_i he
        rw [advance_correct l (by omega) (by omega)] at he
        contradiction
      · rename_i v he
        have hv : v = ⟨Word.ofNat w (l.next.value+1), Word.ofNat w k⟩ := by
          have ha := advance_correct l (by omega) (by omega : l.next.value+l.remaining.value < 2^w)
          rw [show l.remaining.value-1 = k by omega] at ha
          exact Option.some.inj (he.symm.trans ha)
        subst v
        rfl

theorem tickFrame_progress {σ : Type} {m w : ℕ} (f : σ → Fin m → Option σ)
    (hm : m < 2^w) (u v : RunFrame σ m w) (h : tickFrame f hm u = some v) :
    v.loop.next.value = u.loop.next.value + 1 ∧ v.fuel+1 = u.fuel := by
  obtain ⟨l,k,hk,hr,s⟩ := u
  cases k with
  | zero => simp [tickFrame] at h
  | succ k =>
    dsimp only [tickFrame] at h
    cases hf : f s ⟨l.next.value, by omega⟩ with
    | none => simp [Bind.bind, Option.bind, hf] at h
    | some out =>
      simp only [Bind.bind, Option.bind, hf, Option.some.injEq] at h
      rw [← h]
      exact ⟨Word.ofNat_value (by omega),rfl⟩

inductive Reached {σ : Type} {m w : ℕ} (f : σ → Fin m → Option σ) (hm : m < 2^w)
    (s : σ) : RunFrame σ m w → Prop
  | first : Reached f hm s (startFrame hm s)
  | next {u v} : Reached f hm s u → tickFrame f hm u = some v → Reached f hm s v

theorem reached_frame {σ : Type} {m w : ℕ} (f : σ → Fin m → Option σ)
    (hm : m < 2^w) (s : σ) (u : RunFrame σ m w) (h : Reached f hm s u) :
    u.loop.next.value + u.fuel = m ∧
      (serializeWords u.loop.words).length = 3*w ∧ u.fuel < 2^w := by
  refine ⟨?_,by rw [serializeWords_length]; rfl, u.synchronized ▸ u.loop.remaining.fits⟩
  induction h with
  | first =>
    simp [startFrame,Word.ofNat_value (show 0 < 2^w by positivity)]
  | next _ h ih =>
    obtain ⟨h₁,h₂⟩ := tickFrame_progress f hm _ _ h
    omega

theorem run_startFrame {σ : Type} {m w : ℕ} (f : σ → Fin m → Option σ)
    (hm : m < 2^w) (s : σ) :
    runFrame f hm (startFrame hm s) = wholeLoop f hm s := rfl

/-- The gate phase uses the proven transitions on its real callback.
This theorem instantiates the register invariant with the address
decoder, local gate and per-literal signed emitter of the runner. -/
theorem gate_phase_frames {σ : Type} {S B T w : ℕ} (put : Put σ) (C : LocalModel S B)
    (p : Bool) (out : σ) (hcap : gateCount S B T+4 < 2^w)
    (u : RunFrame σ (gateCount S B T) w)
    (h : Reached (emitGate put C w p rfl) (by omega : gateCount S B T < 2^w) out u) :
    u.loop.next.value + u.fuel = gateCount S B T ∧
      (serializeWords u.loop.words).length = 3*w ∧ u.fuel < 2^w :=
  reached_frame _ _ _ _ h

end Grid.CircuitRun
