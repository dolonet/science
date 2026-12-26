import Grid.CookTableauMachine

namespace Grid.TimeCircuit
open Grid.Complexity.CookTableau
variable {q a r : ℕ}

structure Deterministic (M : Machine q a r) where
  select : Fin q → Fin a → Fin r
  source : ∀ s c, (M.commands (select s c)).source = s
  reads : ∀ s c, (M.commands (select s c)).read = c
  unique : ∀ (s : Fin q) (c : Fin a) (j : Fin r),
    (M.commands j).source = s → (M.commands j).read = c → j = select s c

variable {M : Machine q a r} (D : Deterministic M)

def Deterministic.active (c : Config q a) : Instruction q a := M.commands (D.select c.state (c.tape c.head))

def Deterministic.step (c : Config q a) : Config q a :=
  let u := D.active c
  ⟨u.target, c.head + u.motion.delta, Function.update c.tape c.head u.write⟩

theorem Deterministic.step_legal (c : Config q a) :
    M.step c (D.step c) (D.select c.state (c.tape c.head)) := by
  refine ⟨(D.source ..).symm, (D.reads ..).symm, rfl, rfl, ?_, ?_⟩
  · simp [Deterministic.step, Deterministic.active, Function.update]
  · intro z hz
    exact Function.update_noteq hz _ _

theorem Deterministic.step_unique {c d : Config q a} {j : Fin r} (h : M.step c d j) :
    d = D.step c := by
  have he := D.unique _ _ j h.1.symm h.2.1.symm
  subst j
  obtain ⟨_, _, hs, hh, hw, hrest⟩ := h
  have ht : d.tape = (D.step c).tape := by
    funext z
    by_cases hz : z = c.head
    · subst z
      simpa [Deterministic.step, Deterministic.active, Function.update] using hw
    · exact (hrest z hz).trans (Function.update_noteq hz _ _).symm
  cases c
  cases d
  simp only [Deterministic.step, Deterministic.active] at hs hh ht ⊢
  cases hs
  cases hh
  cases ht
  rfl

def Deterministic.execute (input : List (Fin a)) : ℕ → Config q a
  | 0 => M.initial input
  | t + 1 => D.step (execute input t)

theorem Deterministic.history_agrees (input : List (Fin a)) {T : ℕ} (H : History M input T)
    (t : ℕ) (ht : t ≤ T) : H.config ⟨t, by omega⟩ = D.execute input t := by
  induction t with
  | zero => exact H.start
  | succ t ih =>
    let i : Fin T := ⟨t, by omega⟩
    have e := D.step_unique (H.legal i)
    change H.config ⟨t + 1, by omega⟩ = D.step (H.config ⟨t, by omega⟩) at e
    rw [e, ih (by omega)]
    rfl

theorem Deterministic.run_acceptance (input : List (Fin a)) (T : ℕ) :
    M.acceptsAt input T ↔ (D.execute input T).state = M.accept := by
  constructor
  · rintro ⟨H⟩
    exact D.history_agrees input H T le_rfl ▸ H.accept
  · intro h
    let atTime := fun i : Fin (T+1) => D.execute input i.val
    refine ⟨⟨atTime, fun i => D.select (atTime i.castSucc).state
      ((atTime i.castSucc).tape (atTime i.castSucc).head), rfl, ?_, h⟩⟩
    intro i
    exact D.step_legal (atTime i.castSucc)

theorem Deterministic.run_head (input : List (Fin a)) (t : ℕ) :
    -(t : ℤ) ≤ (D.execute input t).head ∧ (D.execute input t).head ≤ t := by
  induction t with
  | zero => simp [Deterministic.execute, Machine.initial]
  | succ t ih =>
    change -((t+1 : ℕ) : ℤ) ≤ (D.execute input t).head + (D.active (D.execute input t)).motion.delta ∧
      (D.execute input t).head + (D.active (D.execute input t)).motion.delta ≤ (t+1 : ℕ)
    cases (D.active (D.execute input t)).motion <;>
      simp only [Motion.delta, Nat.cast_add, Nat.cast_one] <;> omega

/-- A cell records its symbol and, only at the head, the machine state. -/
abbrev Cell (q a : ℕ) := Fin a × Option (Fin q)

def cell (c : Config q a) (z : ℤ) : Cell q a :=
  (c.tape z, if c.head = z then some c.state else none)

def offCell : Cell q a := (M.blank, none)

theorem Deterministic.outside_band (input : List (Fin a)) {t T : ℕ} (ht : t ≤ T) {z : ℤ}
    (hz : z < -(T : ℤ) ∨ (input.length : ℤ) + T < z) :
    cell (D.execute input t) z = offCell (M := M) := by
  have nh : (D.execute input t).head ≠ z := by
    have h := D.run_head input t
    omega
  have bt : (D.execute input t).tape z = M.blank := by
    induction t with
    | zero =>
      change initialTape M.blank input z = M.blank
      rw [initialTape]
      split
      · have hi : (input.length : ℤ) ≤ z := by omega
        have hb : input.length ≤ z.toNat := by simpa using Int.toNat_le_toNat hi
        have hnone : input.get? z.toNat = none := List.get?_eq_none.mpr hb
        simp [hnone]
      · rfl
    | succ t ih =>
      have hn : z ≠ (D.execute input t).head := by
        have h := D.run_head input t
        omega
      exact (Function.update_noteq hn _ _).trans (ih (by omega) (by omega))
  simp [cell, offCell, nh, bt]

def Deterministic.readCommand (p : Cell q a) (s : Fin q) : Instruction q a :=
  M.commands (D.select s p.1)

def Deterministic.arrives (p : Cell q a) (motion : Motion) : Option (Fin q) :=
  p.2.bind fun s =>
    let ins := D.readCommand p s
    if ins.motion = motion then some ins.target else none

/-- The next one-head tableau cell is a fixed three-cell local function. -/
def Deterministic.localUpdate (L C R : Cell q a) : Cell q a :=
  (match C.2 with | none => C.1 | some s => (D.readCommand C s).write,
    (D.arrives L .right).orElse fun _ =>
      (D.arrives C .stay).orElse fun _ => D.arrives R .left)

theorem Deterministic.arrives_cell (c : Config q a) (z : ℤ) (motion : Motion) :
    D.arrives (cell c z) motion =
      if c.head = z ∧ (D.active c).motion = motion then some (D.active c).target else none := by
  by_cases hh : c.head = z
  · have he : c.tape z = c.tape c.head := congrArg c.tape hh.symm
    simp [Deterministic.arrives, Deterministic.readCommand, cell, hh, ← he, Deterministic.active]
  · simp [Deterministic.arrives, cell, hh]

theorem Deterministic.local_step (c : Config q a) (z : ℤ) :
    cell (D.step c) z = D.localUpdate (cell c (z - 1)) (cell c z) (cell c (z + 1)) := by
  apply Prod.ext
  · change Function.update c.tape c.head (D.active c).write z = _
    by_cases hh : c.head = z
    · subst z
      simp [Function.update, Deterministic.localUpdate, cell, Deterministic.readCommand,
        Deterministic.active]
    · simp [Function.update, Deterministic.localUpdate, cell, hh, Ne.symm hh]
  · change (if c.head + (D.active c).motion.delta = z then some (D.active c).target else none) =
      (D.arrives (cell c (z-1)) .right).orElse
        (fun _ => (D.arrives (cell c z) .stay).orElse (fun _ => D.arrives (cell c (z+1)) .left))
    simp only [D.arrives_cell]
    cases hm : (D.active c).motion
    · have he : c.head + (-1) = z ↔ c.head = z + 1 := by omega
      simp [hm, Motion.delta, he]
    · simp [hm, Motion.delta]
    · have he : c.head + 1 = z ↔ c.head = z - 1 := by omega
      simp [hm, Motion.delta, he]

end Grid.TimeCircuit
