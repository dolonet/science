import Grid.WriterRunProgram

/-! Small-step control for scoped register code. A continuation either
resumes a fixed continuation or releases a bank already on the stack.
The ordinary execution never constructs the audit trace. -/
namespace Grid.WriterRun.Program

inductive Stack (w : ℕ) (R : Type) : Type → Type 1
  | halt : Stack w R R
  | following {α β : Type} : (α → Program w β) → Stack w R β → Stack w R α
  | release {α : Type} : Frame w → Stack w R α → Stack w R α

namespace Stack

def bits {w : ℕ} {R : Type} : {α : Type} → Stack w R α → ℕ
  | _, .halt => 0
  | _, .following _ k => bits k
  | _, .release f k => f.bits+bits k

def resume {w : ℕ} {R : Type} : {α : Type} → Stack w R α → Program w α → Program w R
  | _, .halt, p => p
  | _, .following next k, p => resume k (.thenDo p next)
  | _, .release f k, p => resume k (.scope f p)

end Stack

structure State (w : ℕ) (R : Type) : Type 1 where
  localType : Type
  body : Program w localType
  stack : Stack w R localType

def State.program {w : ℕ} {R : Type} (s : State w R) : Program w R := s.stack.resume s.body

private def deliver {w : ℕ} {R : Type} : {α : Type} → Stack w R α → α → Option (State w R)
  | _, .halt, _ => none
  | _, .following next k, a => some ⟨_,next a,k⟩
  | _, .release _ k, a => some ⟨_,.done a,k⟩

def step {w : ℕ} {R : Type} : State w R → Option (State w R)
  | ⟨_,.thenDo p next,k⟩ => some ⟨_,p,.following next k⟩
  | ⟨_,.scope f p,k⟩ => some ⟨_,p,.release f k⟩
  | ⟨_,.compute f,k⟩ => some ⟨_,.done (f ()),k⟩
  | ⟨_,.done a,k⟩ => deliver k a

/-- The newer program has the same result and every reported frame is
bounded by a frame of the former program at the same nesting level. -/
private def Refines {w : ℕ} {R : Type} (older newer : Program w R) : Prop :=
  older.value = newer.value ∧
  ∀ n j, j ∈ (newer.audit n).2 → ∃ k ∈ (older.audit n).2, j ≤ k

private theorem ref_refl {w : ℕ} {R : Type} (p : Program w R) : Refines p p :=
  ⟨rfl,fun _ j hj => ⟨j,hj,le_rfl⟩⟩

private theorem ref_following {w : ℕ} {α β : Type} {p q : Program w α} (h : Refines p q)
    (f : α → Program w β) : Refines (.thenDo p f) (.thenDo q f) := by
  refine ⟨by simp only [value_then,h.1],?_⟩
  intro n j hj
  simp only [audit,audit_value,List.mem_append] at hj ⊢
  rcases hj with hj|hj
  · obtain ⟨t,ht,he⟩ := h.2 n j hj
    exact ⟨t,Or.inl ht,he⟩
  · rw [← h.1] at hj
    exact ⟨j,Or.inr hj,le_rfl⟩

private theorem ref_scope {w : ℕ} {α : Type} {p q : Program w α} (h : Refines p q)
    (f : Frame w) : Refines (.scope f p) (.scope f q) :=
  ⟨h.1,fun n j hj => h.2 (n+f.bits) j hj⟩

private theorem ref_stack {w : ℕ} {α R : Type} {p q : Program w α} (h : Refines p q)
    (k : Stack w R α) : Refines (k.resume p) (k.resume q) := by
  induction k with
  | halt => exact h
  | following next _ ih => exact ih (ref_following h next)
  | release f _ ih => exact ih (ref_scope h f)

private theorem ref_compute {w : ℕ} {α : Type} (f : Unit → α) :
    Refines (.compute (w:=w) f) (.done (f ())) :=
  ⟨rfl,fun _ j hj => ⟨j,hj,le_rfl⟩⟩

private theorem ref_next {w : ℕ} {α β : Type} (a : α) (f : α → Program w β) :
    Refines (.thenDo (.done (w:=w) a) f) (f a) := by
  refine ⟨rfl,fun n j hj => ⟨j, ?_,le_rfl⟩⟩
  exact List.mem_append.mpr (Or.inr hj)

private theorem ref_release {w : ℕ} {α : Type} (f : Frame w) (a : α) :
    Refines (.scope f (.done a)) (.done a) := by
  refine ⟨rfl,fun n j hj => ⟨n+f.bits,by simp [audit],?_⟩⟩
  have he : j = n := by simpa [audit] using hj
  omega

private theorem step_refines {w : ℕ} {R : Type} {s t : State w R} (h : step s = some t) :
    Refines s.program t.program := by
  obtain ⟨α,p,k⟩ := s
  cases p with
  | thenDo p next =>
    have he := Option.some.inj (show some ⟨_,p,.following next k⟩ = some t from h)
    subst t
    exact ref_refl _
  | scope f p =>
    have he := Option.some.inj (show some ⟨_,p,.release f k⟩ = some t from h)
    subst t
    exact ref_refl _
  | compute f =>
    have he := Option.some.inj (show some ⟨_,.done (f ()),k⟩ = some t from h)
    subst t
    exact ref_stack (ref_compute f) k
  | done a =>
    cases k with
    | halt => contradiction
    | following f k =>
      have he := Option.some.inj (show some ⟨_,f a,k⟩ = some t from h)
      subst t
      exact ref_stack (ref_next a f) k
    | release f k =>
      have he := Option.some.inj (show some ⟨_,.done a,k⟩ = some t from h)
      subst t
      exact ref_stack (ref_release f a) k

inductive Reached {w : ℕ} {R : Type} (p : Program w R) : State w R → Prop
  | first : Reached p ⟨R,p,.halt⟩
  | next {s t} : Reached p s → step s = some t → Reached p t

theorem reached_within {w : ℕ} {R : Type} {p : Program w R} {s : State w R} {c : ℕ}
    (hp : Within p c) (hs : Reached p s) : Within s.program c := by
  induction hs with
  | first => exact hp
  | next _ ht ih =>
    intro n j hj
    obtain ⟨k,hk,hjk⟩ := (step_refines ht).2 n j hj
    exact hjk.trans (ih n k hk)

theorem reached_value {w : ℕ} {R : Type} {p : Program w R} {s : State w R} (h : Reached p s) :
    s.program.value = p.value := by
  induction h with
  | first => rfl
  | next _ ht ih => exact (step_refines ht).1.symm.trans ih

private theorem has_audit {w : ℕ} {R : Type} (p : Program w R) (n : ℕ) :
    ∃ j ∈ (p.audit n).2, n ≤ j := by
  induction p generalizing n with
  | done _ | compute _ => exact ⟨n,by simp [audit],le_rfl⟩
  | thenDo _ _ hp _ =>
    obtain ⟨j,hj,he⟩ := hp n
    exact ⟨j,List.mem_append.mpr (Or.inl hj),he⟩
  | scope f p ih =>
    obtain ⟨j,hj,he⟩ := ih (n+f.bits)
    exact ⟨j,hj,(Nat.le_add_right ..).trans he⟩

private theorem Stack.in_audit {w : ℕ} {R α : Type} (k : Stack w R α) (p : Program w α) (n b : ℕ)
    (hp : ∃ j ∈ (p.audit (n+k.bits)).2, n+k.bits+b ≤ j) :
    ∃ j ∈ ((k.resume p).audit n).2, n+k.bits+b ≤ j := by
  induction k generalizing n b with
  | halt => exact hp
  | following f k ih =>
    apply ih
    obtain ⟨j,hj,he⟩ := hp
    exact ⟨j,List.mem_append.mpr (Or.inl hj),he⟩
  | release f k ih =>
    have he : n+k.bits+f.bits = n+(Stack.release f k).bits := by simp [Stack.bits]; omega
    obtain ⟨j,hj,hjb⟩ := hp
    have hb : n+k.bits+(b+f.bits) ≤ j := by
      change n+(f.bits+k.bits)+b ≤ j at hjb
      omega
    have H := ih (.scope f p) n (b+f.bits) ⟨j,by rw [audit,he]; exact hj,hb⟩
    obtain ⟨j',hj',hb⟩ := H
    exact ⟨j',hj',by change n+(f.bits+k.bits)+b ≤ j'; omega⟩

theorem reached_bits {w : ℕ} {R : Type} {p : Program w R} {s : State w R} {c : ℕ}
    (hp : Within p c) (hs : Reached p s) : s.stack.bits ≤ c := by
  obtain ⟨j,hj,h⟩ := s.stack.in_audit s.body 0 0 (by simpa using has_audit s.body s.stack.bits)
  have H := reached_within hp hs 0 j hj
  omega

abbrev Moves {w : ℕ} {R : Type} : State w R → State w R → Prop :=
  Relation.ReflTransGen (fun s t => step s = some t)

theorem evaluates {w : ℕ} {R α : Type} (p : Program w α) (k : Stack w R α) :
    Moves ⟨_,p,k⟩ ⟨_,.done p.value,k⟩ := by
  induction p with
  | done _ => exact Relation.ReflTransGen.refl
  | compute _ => exact Relation.ReflTransGen.single (by rfl)
  | scope f p ih =>
    have he : Moves ⟨_,.scope f p,k⟩ ⟨_,p,.release f k⟩ := Relation.ReflTransGen.single (by rfl)
    exact (he.trans (ih (.release f k))).tail (by rfl)
  | thenDo p next hp hk =>
    have he : Moves ⟨_,.thenDo p next,k⟩ ⟨_,p,.following next k⟩ := Relation.ReflTransGen.single (by rfl)
    have hd : Moves ⟨_,p,.following next k⟩ ⟨_,next p.value,k⟩ :=
      (hp (.following next k)).tail (by rfl)
    exact he.trans (hd.trans (hk p.value k))

private theorem reached_trans {w : ℕ} {R : Type} {p : Program w R} {s t : State w R}
    (hs : Reached p s) (h : Moves s t) : Reached p t := by
  induction h with
  | refl => exact hs
  | tail _ ht ih => exact Reached.next ih ht

theorem completes {w : ℕ} {R : Type} (p : Program w R) : Reached p ⟨R,.done p.value,.halt⟩ :=
  reached_trans Reached.first (evaluates p Stack.halt)

end Grid.WriterRun.Program
