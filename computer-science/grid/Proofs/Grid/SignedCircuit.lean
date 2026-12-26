import Grid.SignedGraph

/-! A topologically numbered monotone circuit. The polarity bit selects
either Horn or dual Horn constraints on the same row. -/
namespace Grid.Complexity.Guard
open Finset Row Succinct

variable {m : ℕ}

inductive Gate (m : ℕ)
  | const (b : Bool)
  | both (a b : Fin m)
  | either (a b : Fin m)

def Gate.earlier (i : Fin m) : Gate m → Prop
  | .const _ => True
  | .both a b | .either a b => a < i ∧ b < i

structure Circuit (m : ℕ) where
  gate : Fin m → Gate m
  ordered : ∀ i, Gate.earlier i (gate i)
  out : Fin m

def Gate.eval (x : Image m) : Gate m → Bool
  | .const b => b
  | .both a b => x a && x b
  | .either a b => x a || x b

def run (C : Circuit m) : ℕ → Image m
  | 0 => blank _
  | n+1 => fun i => (C.gate i).eval (run C n)

theorem run_stable (C : Circuit m) (n k : ℕ) (i : Fin m)
    (hn : i.val < n) (hk : i.val < k) : run C n i = run C k i := by
  induction n generalizing k i with
  | zero => omega
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      have ho := C.ordered i
      simp only [run]
      cases he : C.gate i <;> rw [he] at ho <;> simp only [Gate.earlier] at ho
      · rfl
      · simp only [Gate.eval,ih k _ (lt_of_lt_of_le ho.1 (Nat.le_of_lt_succ hn))
          (lt_of_lt_of_le ho.1 (Nat.le_of_lt_succ hk)),
          ih k _ (lt_of_lt_of_le ho.2 (Nat.le_of_lt_succ hn))
          (lt_of_lt_of_le ho.2 (Nat.le_of_lt_succ hk))]
      · simp only [Gate.eval,ih k _ (lt_of_lt_of_le ho.1 (Nat.le_of_lt_succ hn))
          (lt_of_lt_of_le ho.1 (Nat.le_of_lt_succ hk)),
          ih k _ (lt_of_lt_of_le ho.2 (Nat.le_of_lt_succ hn))
          (lt_of_lt_of_le ho.2 (Nat.le_of_lt_succ hk))]

theorem run_eval (C : Circuit m) (i : Fin m) :
    run C m i = (C.gate i).eval (run C m) :=
  run_stable C m (m+1) i i.isLt (by omega)

def Gate.rules (b : Bool) (i : Fin m) : Gate m → Finset (Step m)
  | .const false => ∅
  | .const true => {if b then edge (s m) (interior i) else edge (interior i) (t m)}
  | .both j k => {if b then join (interior j) (interior k) (interior i)
      else fork (interior i) (interior j) (interior k)}
  | .either j k => {if b then edge (interior j) (interior i) else edge (interior i) (interior j),
                    if b then edge (interior k) (interior i) else edge (interior i) (interior k)}

def readBits (b : Bool) (x : Image (m+3)) : Image m :=
  fun i => decide (x (interior i) = b)

theorem gate_spec (b : Bool) (i : Fin m) (g : Gate m) {x : Image (m+3)}
    (hs : x (s m) = true) (ht : x (t m) = false) :
    (∀ u ∈ g.rules b i, ¬ fires u x) ↔
      (g.eval (readBits b x) = true → readBits b x i = true) := by
  cases b <;> cases g with
  | const v => cases v <;> simp [Gate.rules,Gate.eval,readBits,hs,ht,edge_ok]
  | both j k | either j k =>
    cases hj : x (interior j) <;> cases hk : x (interior k) <;>
      simp [Gate.rules,Gate.eval,readBits,hs,ht,edge_ok,join_ok,fork_ok,hj,hk,
        forall_mem_insert]


theorem run_forced (C : Circuit m) (x : Image m)
    (hx : ∀ i, (C.gate i).eval x = true → x i = true) (n : ℕ) :
    ∀ i, run C n i = true → x i = true := by
  induction n with
  | zero => simp [run,blank]
  | succ n ih =>
    intro i hi
    apply hx
    simp only [run] at hi
    cases he : C.gate i with
    | const v => rwa [he] at hi
    | both a b =>
      rw [he] at hi
      simp only [Gate.eval,Bool.and_eq_true] at hi ⊢
      exact ⟨ih a hi.1,ih b hi.2⟩
    | either a b =>
      rw [he] at hi
      simp only [Gate.eval,Bool.or_eq_true] at hi ⊢
      exact hi.imp (ih a) (ih b)

def gates (b : Bool) (C : Circuit m) :=
  insert (if b then edge (interior C.out) (t m) else edge (s m) (interior C.out))
    (univ.biUnion (fun i => (C.gate i).rules b i))

theorem gates_ok (b : Bool) (C : Circuit m) {x : Image (m+3)}
    (hs : x (s m) = true) (ht : x (t m) = false) :
    (∀ u ∈ gates b C, ¬ fires u x) ↔
      readBits b x C.out ≠ true ∧
      ∀ i, (C.gate i).eval (readBits b x) = true → readBits b x i = true := by
  simp only [gates,forall_mem_insert,mem_biUnion,forall_exists_index,and_imp,
    mem_univ,true_implies,show (∀ u i, u ∈ (C.gate i).rules b i → ¬ fires u x) ↔
      (∀ i u, u ∈ (C.gate i).rules b i → ¬ fires u x) from forall_comm,
    gate_spec b _ _ hs ht]
  cases b <;> simp [readBits,edge_ok,ht,hs]

theorem gates_iff (b : Bool) (C : Circuit m) :
    ¬ possible (gates b C) ↔ run C m C.out = true := by
  constructor
  · intro hn
    by_contra hb
    let x := extend (m := m) (fun i => decide (run C m i = b))
    have hr : readBits b x = run C m := by
      funext i
      cases b <;> simp [readBits,x]
    refine hn ⟨x,extend_s _,extend_r _,extend_t _,
      (gates_ok b C (extend_s _) (extend_t _)).mpr ?_⟩
    change readBits b x C.out ≠ true ∧ _
    rw [hr]
    exact ⟨hb,fun i h => (run_eval C i).trans h⟩
  · rintro hout ⟨x,hs,_,ht,h⟩
    obtain ⟨ho,hg⟩ := (gates_ok b C hs ht).mp h
    exact ho (run_forced C _ hg m C.out hout)


def limits (b : Bool) (u : Step m) :=
  u.pos.Nonempty ∧ bounded (if b then 2 else 1) (if b then 1 else 2) 3 u

theorem limits_edge (b : Bool) (a c : Fin (m+3)) : limits b (edge a c) := by
  exact ⟨by simp [edge],(basic_edge ..).mono (by split <;> decide)
    (by split <;> decide) (by decide)⟩

theorem rule_bounds (b : Bool) (i : Fin m) (g : Gate m) :
    (g.rules b i).card ≤ 2 ∧ ∀ u ∈ g.rules b i, limits b u := by
  cases b <;> cases g with
  | const v => cases v <;> simp [Gate.rules,limits_edge]
  | both j k =>
    simp only [Gate.rules,Bool.false_eq_true,↓reduceIte,card_singleton,
      mem_singleton,forall_eq]
    first
    | exact ⟨by decide,by simp [fork],basic_fork ..⟩
    | exact ⟨by decide,by simp [join],basic_join ..⟩
  | either j k =>
    simp only [Gate.rules,Bool.false_eq_true,↓reduceIte,forall_mem_insert,mem_singleton,forall_eq]
    exact ⟨(card_insert_le ..).trans (by simp),limits_edge ..,limits_edge ..⟩

theorem circuit_value (b : Bool) (C : Circuit m) :
    let Q := gates b C
    represents Q (run C m C.out = true) ∧ Clean (cells (m+3)) (output Q) ∧
    (output Q).card ≤ 3*m + 5 ∧
    ∀ u ∈ output Q, bounded (if b then 2 else 1) (if b then 1 else 2) 3 u := by
  have H : ∀ u ∈ gates b C, limits b u := by
    rw [gates,forall_mem_insert]
    refine ⟨by split <;> exact limits_edge ..,?_⟩
    intro u hu
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hu
    exact (rule_bounds b i _).2 u hi
  obtain ⟨hc,hl,hw⟩ := output_spec (by split <;> decide) (by split <;> decide)
    (by decide) (fun u hu => (H u hu).2)
  refine ⟨represent (fun u hu => (H u hu).1) (gates_iff b C),hc,hl.trans ?_,hw⟩
  have h : (gates b C).card ≤ m*2 + 1 := by
    refine (card_insert_le ..).trans (Nat.succ_le_succ (card_biUnion_le.trans
      ((sum_le_sum (fun i _ => (rule_bounds b i _).1)).trans ?_)))
    simp
  omega

end Grid.Complexity.Guard
