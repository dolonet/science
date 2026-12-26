import Grid.TimeCircuitLayout

namespace Grid.TimeCircuit
open Grid.Complexity.Guard
variable {S B T : ℕ}

/-- A finite band with a fixed local update rule and designated boundary value. -/
structure LocalModel (S B : ℕ) where
  blank : Fin S
  initial : Fin B → Fin S
  left : Fin B → Option (Fin B)
  right : Fin B → Option (Fin B)
  update : Fin S → Fin S → Fin S → Fin S
  accepting : Fin S → Bool

def LocalModel.values (C : LocalModel S B) : ℕ → Fin B → Fin S
  | 0 => C.initial
  | t+1 => fun p => C.update
      (((C.left p).map (values C t)).getD C.blank)
      (values C t p)
      (((C.right p).map (values C t)).getD C.blank)

def previousTime (t : Fin (T+1)) : Fin (T+1) :=
  ⟨t.val - 1, by have := t.isLt; omega⟩

theorem previous_lt (t : Fin (T+1)) (h : t.val ≠ 0) : previousTime t < t := by
  change t.val - 1 < t.val
  omega

def LocalModel.readId (C : LocalModel S B) (t : Fin (T+1))
    (p : Option (Fin B)) (a : Fin S) : Fin (gateCount S B T) :=
  match p with
  | none => constId (decide (C.blank = a))
  | some p => bodyId t p a (lastSlot S)

theorem read_before (C : LocalModel S B) {t u : Fin (T+1)} (h : t < u)
    (p : Option (Fin B)) (v : Fin B) (a b : Fin S) (k : Fin (slots S)) :
    C.readId t p a < bodyId u v b k := by
  cases p with
  | none => exact const_before_body _ _
  | some p => exact body_before_layer h _ _ _ _ _ _

def localGate (C : LocalModel S B) (t : Fin (T+1)) (p : Fin B) (a : Fin S)
    (j : Fin (triples S)) (f : Fin 3) : Gate (gateCount S B T) :=
  let v := (tripleIndex S).symm j
  if f.val = 0 then
    .both (C.readId (previousTime t) (C.left p) v.1)
      (C.readId (previousTime t) (some p) v.2.1)
  else if f.val = 1 then
    if C.update v.1 v.2.1 v.2.2 = a then
      .both (bodyId t p a (branchSlot j 0)) (C.readId (previousTime t) (C.right p) v.2.2)
    else .const false
  else
    .either (bodyId t p a (prevSlot j)) (bodyId t p a (branchSlot j 1))

theorem localGate_ordered (C : LocalModel S B) (t : Fin (T+1)) (ht : t.val ≠ 0)
    (p : Fin B) (a : Fin S) (j : Fin (triples S)) (f : Fin 3) :
    Gate.earlier (bodyId t p a (branchSlot j f)) (localGate C t p a j f) := by
  unfold localGate
  dsimp only
  split
  · exact ⟨read_before C (previous_lt t ht) _ _ _ _ _, read_before C (previous_lt t ht) _ _ _ _ _⟩
  · rename_i h0
    split
    · rename_i h1
      split
      · exact ⟨body_before_slot _ _ _ (branch_flag_before j (by change 0 < f.val; omega)),
          read_before C (previous_lt t ht) _ _ _ _ _⟩
      · trivial
    · rename_i h1
      have hf : f = 2 := Fin.ext (by have := f.isLt; omega)
      subst f
      exact ⟨body_before_slot _ _ _ (prev_before j),
        body_before_slot _ _ _ (branch_flag_before j (by decide))⟩

def bodyGate (C : LocalModel S B) (t : Fin (T+1)) (p : Fin B) (a : Fin S)
    (k : Fin (slots S)) : Gate (gateCount S B T) :=
  if t.val = 0 then .const (decide (C.initial p = a)) else
  match (slotIndex S).symm k with
  | .inl _ => .const false
  | .inr (j, f) => localGate C t p a j f

theorem bodyGate_ordered (C : LocalModel S B) (t : Fin (T+1)) (p : Fin B) (a : Fin S)
    (k : Fin (slots S)) : Gate.earlier (bodyId t p a k) (bodyGate C t p a k) := by
  unfold bodyGate
  split
  · trivial
  · rename_i ht
    cases he : (slotIndex S).symm k with
    | inl v => trivial
    | inr jf =>
      obtain ⟨j,f⟩ := jf
      have hk : k = branchSlot j f := by
        unfold branchSlot
        rw [← he, Equiv.apply_symm_apply]
      rw [hk]
      exact localGate_ordered C t ht p a j f

def finalGate (C : LocalModel S B) (T : ℕ) (j : Fin (B*S+1)) : Gate (gateCount S B T) :=
  if h : j.val = 0 then .const false else
  let i : Fin (B*S) := ⟨j.val-1, by have := j.isLt; omega⟩
  let p := (finProdFinEquiv : Fin B × Fin S ≃ _).symm i
  let old : Fin (B*S+1) := ⟨i.val, i.isLt.trans (Nat.lt_succ_self _)⟩
  .either (outId old) (if C.accepting p.2 then bodyId (Fin.last T) p.1 p.2 (lastSlot S)
    else constId false)

theorem finalGate_ordered (C : LocalModel S B) (T : ℕ) (j : Fin (B*S+1)) :
    Gate.earlier (outId (T := T) j) (finalGate C T j) := by
  unfold finalGate
  split
  · trivial
  · rename_i hj
    dsimp only
    apply And.intro
    · exact out_before (by change j.val - 1 < j.val; omega)
    · split
      · exact body_before_out _ _
      · exact const_before_out _ _

def nodeGate (C : LocalModel S B) : Address S B T → Gate (gateCount S B T)
  | .inl b => .const b
  | .inr (.inl (t,p,a,k)) => bodyGate C t p a k
  | .inr (.inr j) => finalGate C T j

theorem nodeGate_ordered (C : LocalModel S B) (i : Address S B T) :
    Gate.earlier (addrIndex S B T i) (nodeGate C i) := by
  rcases i with _b | ⟨t,p,a,k⟩ | j
  · trivial
  · exact bodyGate_ordered C t p a k
  · exact finalGate_ordered C T j

/-- Gate lookup decodes only one address and its local dependencies. -/
def LocalModel.circuit (C : LocalModel S B) (T : ℕ) : Circuit (gateCount S B T) where
  gate := nodeGate C ∘ (addrIndex S B T).symm
  ordered i := by
    have h := nodeGate_ordered C ((addrIndex S B T).symm i)
    simpa [Function.comp_def] using h
  out := outId (Fin.last (B*S))

@[simp] theorem gate_at (C : LocalModel S B) (i : Address S B T) :
    (C.circuit T).gate (addrIndex S B T i) = nodeGate C i := by
  simp [LocalModel.circuit, Function.comp_def]

end Grid.TimeCircuit
