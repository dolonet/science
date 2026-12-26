import Grid.CookTableauCNF

/-! A finite-control nondeterministic one-tape machine with a two-sided
integer tape. Its explicitly indexed transition list is the only branching
source. A stationary transition can pad an accepting computation. -/

namespace Grid.Complexity.CookTableau

inductive Motion
  | left
  | stay
  | right
  deriving DecidableEq

def Motion.delta : Motion → ℤ
  | .left => -1
  | .stay => 0
  | .right => 1

structure Instruction (q a : ℕ) where
  source : Fin q
  read : Fin a
  target : Fin q
  write : Fin a
  motion : Motion

structure Machine (q a r : ℕ) where
  start : Fin q
  accept : Fin q
  blank : Fin a
  commands : Fin r → Instruction q a

structure Config (q a : ℕ) where
  state : Fin q
  head : ℤ
  tape : ℤ → Fin a

def initialTape {a : ℕ} (blank : Fin a) (input : List (Fin a)) (z : ℤ) : Fin a :=
  if 0 ≤ z then (input.get? z.toNat).getD blank else blank

def Machine.initial (M : Machine q a r) (input : List (Fin a)) : Config q a :=
  ⟨M.start,0,initialTape M.blank input⟩

def Machine.step (M : Machine q a r) (c d : Config q a) (k : Fin r) : Prop :=
  let u := M.commands k
  c.state = u.source ∧ c.tape c.head = u.read ∧
  d.state = u.target ∧ d.head = c.head + u.motion.delta ∧
  d.tape c.head = u.write ∧ ∀ z, z ≠ c.head → d.tape z = c.tape z

structure History (M : Machine q a r) (input : List (Fin a)) (T : ℕ) where
  config : Fin (T+1) → Config q a
  choice : Fin T → Fin r
  start : config 0 = M.initial input
  legal : ∀ i, M.step (config i.castSucc) (config i.succ) (choice i)
  accept : (config (Fin.last T)).state = M.accept

def Machine.acceptsAt (M : Machine q a r) (input : List (Fin a)) (T : ℕ) : Prop :=
  Nonempty (History M input T)

def Machine.acceptingLoops (M : Machine q a r) : Prop :=
  ∀ c : Fin a, ∃ k : Fin r,
    M.commands k = ⟨M.accept,c,M.accept,c,.stay⟩

def band (n T : ℕ) : ℕ := n + 2*T + 1

def address (n T : ℕ) (p : Fin (band n T)) : ℤ := (p.val:ℤ)-T

def position (n T : ℕ) (z : ℤ) (lo : -(T:ℤ) ≤ z) (hi : z < (n:ℤ)+T+1) :
    Fin (band n T) :=
  ⟨(z+T).toNat,by
    have h := Int.toNat_of_nonneg (show 0 ≤ z+T by omega)
    unfold band
    omega⟩

@[simp] theorem address_position (n T : ℕ) (z : ℤ) (lo : -(T:ℤ) ≤ z)
    (hi : z < (n:ℤ)+T+1) : address n T (position n T z lo hi) = z := by
  change ((z+T).toNat:ℤ)-T = z
  have he := Int.toNat_of_nonneg (show 0 ≤ z+T by omega)
  omega

theorem address_bounds (n T : ℕ) (p : Fin (band n T)) :
    -(T:ℤ) ≤ address n T p ∧ address n T p < (n:ℤ)+T+1 := by
  have hp := p.isLt
  unfold address band at *
  omega

theorem address_injective (n T : ℕ) : Function.Injective (address n T) := by
  intro p s h
  apply Fin.ext
  unfold address at h
  omega

def movedPosition (n T : ℕ) (p : Fin (band n T)) (d : Motion) : Option (Fin (band n T)) :=
  let z := address n T p + d.delta
  if h : -(T:ℤ) ≤ z ∧ z < (n:ℤ)+T+1 then some (position n T z h.1 h.2) else none

theorem movedPosition_iff {n T : ℕ} {p s : Fin (band n T)} {d : Motion} :
    movedPosition n T p d = some s ↔ address n T s = address n T p+d.delta := by
  unfold movedPosition
  dsimp only
  split
  · rw [Option.some.injEq]
    constructor
    · intro he
      rw [← he,address_position]
    · intro he
      apply address_injective n T
      rw [address_position,he]
  · rename_i h
    constructor
    · intro h'
      contradiction
    · intro h'
      exact (h (h' ▸ address_bounds n T s)).elim

structure BoundedConfig (q a B : ℕ) where
  state : Fin q
  head : Fin B
  tape : Fin B → Fin a

def Machine.boundedInitial (M : Machine q a r) (input : List (Fin a)) (T : ℕ) :
    BoundedConfig q a (band input.length T) :=
  ⟨M.start,position input.length T 0 (by omega) (by omega),
    fun p => initialTape M.blank input (address input.length T p)⟩

def Machine.boundedStep (M : Machine q a r) (n T : ℕ)
    (c d : BoundedConfig q a (band n T)) (k : Fin r) : Prop :=
  let u := M.commands k
  c.state = u.source ∧ c.tape c.head = u.read ∧
  d.state = u.target ∧ movedPosition n T c.head u.motion = some d.head ∧
  d.tape c.head = u.write ∧ ∀ p, p ≠ c.head → d.tape p = c.tape p

structure BoundedHistory (M : Machine q a r) (input : List (Fin a)) (T : ℕ) where
  config : Fin (T+1) → BoundedConfig q a (band input.length T)
  choice : Fin T → Fin r
  start : config 0 = M.boundedInitial input T
  legal : ∀ i, M.boundedStep input.length T (config i.castSucc) (config i.succ) (choice i)
  accept : (config (Fin.last T)).state = M.accept

private theorem history_head_bound {M : Machine q a r} {input : List (Fin a)}
    {T : ℕ} (H : History M input T) (k : ℕ) (hk : k ≤ T) :
    -(k:ℤ) ≤ (H.config ⟨k,by omega⟩).head ∧ (H.config ⟨k,by omega⟩).head ≤ k := by
  induction k with
  | zero =>
    change -(0:ℤ) ≤ (H.config 0).head ∧ (H.config 0).head ≤ 0
    rw [H.start]
    simp [Machine.initial]
  | succ k ih =>
    let i : Fin T := ⟨k,hk⟩
    have h := (H.legal i).2.2.2.1
    have hu := ih (Nat.le_of_succ_le hk)
    set v := (M.commands (H.choice i)).motion
    change (H.config ⟨k+1,by omega⟩).head = (H.config ⟨k,by omega⟩).head+v.delta at h
    rw [h]
    cases v <;> simp only [Motion.delta,Nat.cast_succ] <;> omega

/-- The selected tape band contains all visited positions of a T-step
history. Restricting and extending tapes preserve the machine's step rule. -/
theorem bounded_history_iff (M : Machine q a r) (input : List (Fin a)) (T : ℕ) :
    Nonempty (BoundedHistory M input T) ↔ M.acceptsAt input T := by
  constructor
  · rintro ⟨H⟩
    let tape := fun (i : Fin (T+1)) (z : ℤ) =>
      if h : -(T:ℤ) ≤ z ∧ z < (input.length:ℤ)+T+1 then
        (H.config i).tape (position input.length T z h.1 h.2)
      else initialTape M.blank input z
    let expand : Fin (T+1) → Config q a := fun i =>
      ⟨(H.config i).state,address input.length T (H.config i).head,tape i⟩
    have he (i : Fin (T+1)) (p : Fin (band input.length T)) :
        tape i (address input.length T p) = (H.config i).tape p := by
      dsimp only [tape]
      rw [dif_pos (address_bounds _ _ p)]
      congr 1
      apply address_injective input.length T
      rw [address_position]
    refine ⟨⟨expand,H.choice,?_,?_,H.accept⟩⟩
    · change (⟨(H.config 0).state,address input.length T (H.config 0).head,tape 0⟩ : Config q a) = _
      rw [Machine.initial]
      congr
      · rw [H.start]; rfl
      · rw [H.start]; exact address_position _ _ 0 (by omega) (by omega)
      · funext z
        dsimp only [tape]
        split
        · rw [H.start]
          simp [Machine.boundedInitial]
        · rfl
    · intro i
      obtain ⟨hs,hr,ht,hh,hw,hcopy⟩ := H.legal i
      change (H.config i.castSucc).state = _ ∧ tape i.castSucc _ = _ ∧
        (H.config i.succ).state = _ ∧ address input.length T _ = _ ∧
        tape i.succ _ = _ ∧ _
      refine ⟨hs,(he _ _).trans hr,ht,movedPosition_iff.mp hh,(he _ _).trans hw,?_⟩
      intro z hz
      change tape i.succ z = tape i.castSucc z
      dsimp only [tape]
      split
      · rename_i h
        apply hcopy
        intro he'
        have he'' := congrArg (address input.length T) he'
        rw [address_position] at he''
        exact hz he''
      · rfl
  · rintro ⟨H⟩
    have hh (i : Fin (T+1)) : -(T:ℤ) ≤ (H.config i).head ∧
        (H.config i).head < (input.length:ℤ)+T+1 := by
      have hs := history_head_bound H i.val (by omega)
      change -(i.val:ℤ) ≤ (H.config i).head ∧ (H.config i).head ≤ i.val at hs
      omega
    let narrow : Fin (T+1) → BoundedConfig q a (band input.length T) := fun i =>
      ⟨(H.config i).state,position input.length T (H.config i).head (hh i).1 (hh i).2,
        fun p => (H.config i).tape (address input.length T p)⟩
    have he (i : Fin (T+1)) :
        address input.length T (narrow i).head = (H.config i).head := address_position _ _ _ (hh i).1 (hh i).2
    refine ⟨⟨narrow,H.choice,?_,?_,H.accept⟩⟩
    · have hstate := congrArg Config.state H.start
      have hhead := congrArg Config.head H.start
      have htape := congrArg Config.tape H.start
      change (⟨(H.config 0).state,(narrow 0).head,(narrow 0).tape⟩ : BoundedConfig q a _) = _
      rw [Machine.boundedInitial]
      congr
      · apply address_injective input.length T
        rw [he,address_position]
        exact hhead
      · funext p
        exact congrFun htape _
    · intro i
      obtain ⟨hs,hr,ht,hhead,hw,hcopy⟩ := H.legal i
      refine ⟨hs,?_,ht,movedPosition_iff.mpr ?_,?_,?_⟩
      · change (H.config i.castSucc).tape (address input.length T (narrow i.castSucc).head) = _
        rw [he]
        exact hr
      · rw [he,he]
        exact hhead
      · change (H.config i.succ).tape (address input.length T (narrow i.castSucc).head) = _
        rw [he]
        exact hw
      · intro p hp
        change (H.config i.succ).tape (address input.length T p) =
          (H.config i.castSucc).tape (address input.length T p)
        apply hcopy
        rw [← he i.castSucc]
        exact fun h => hp (address_injective _ _ h)

end Grid.Complexity.CookTableau
