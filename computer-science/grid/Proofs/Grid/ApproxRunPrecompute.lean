import Grid.ApproxRunSmall

/-! A computable offline builder for the fixed small-arity catalogue.
It tests finite term lists on every input row. The online algorithm
only scans the resulting catalogue. -/
namespace Grid.ApproxRun
open Complexity
open Tripartite (inputRow inputRow_bijective)

def termPool : (n : ℕ) → List (Term n)
  | 0 => [Fin.elim0]
  | n+1 => (termPool n).bind fun t => [Fin.cons none t,Fin.cons (some false) t,Fin.cons (some true) t]

theorem termPool_complete {n : ℕ} (t : Term n) : t ∈ termPool n := by
  induction n with
  | zero =>
    have h : t = Fin.elim0 := by funext i; exact Fin.elim0 i
    rw [h]
    simp [termPool]
  | succ n ih =>
    let tail := t ∘ Fin.succ
    have h : Fin.cons (t 0) tail = t := by funext i; cases i using Fin.cases <;> rfl
    conv_lhs => rw [← h]
    apply List.mem_bind.mpr
    refine ⟨tail,ih tail,?_⟩
    cases t 0 with
    | none => simp
    | some b => cases b <;> simp

def planPool {α : Type} (pool : List α) : ℕ → List (List α)
  | 0 => [[]]
  | r+1 => pool.bind fun x => (planPool pool r).map (x::·)

theorem planPool_complete {α : Type} (pool : List α) (p : List α) (h : ∀ a ∈ p, a ∈ pool) :
    p ∈ planPool pool p.length := by
  induction p with
  | nil => simp [planPool]
  | cons a p ih =>
    apply List.mem_bind.mpr
    exact ⟨a,h _ (List.mem_cons_self ..),List.mem_map.mpr
      ⟨p,ih (fun x hx => h _ (List.mem_cons_of_mem _ hx)),rfl⟩⟩

def termCheck {n : ℕ} (t : Term n) (x : Image n) : Bool :=
  (List.finRange n).all fun i => match t i with
    | none => true
    | some b => x i == b

theorem termCheck_value {n : ℕ} (t : Term n) (x : Image n) :
    termCheck t x = true ↔ Holds t x := by
  simp only [termCheck,List.all_eq_true,List.mem_finRange,true_implies,Holds]
  constructor
  · intro h i b hi
    have hh := h i
    rwa [hi,beq_iff_eq] at hh
  · intro h i
    cases hi : t i with
    | none => rfl
    | some b => exact (beq_iff_eq _ _).mpr (h i b hi)

def modelsCheck (T : Truth) (ts : List (Term T.arity)) : Bool :=
  (List.finRange (2^T.arity)).all fun i =>
    (ts.any (fun t => termCheck t (inputRow T.arity i))) == T.at i

def Represents (T : Truth) (ts : List (Term T.arity)) : Prop :=
  ∀ x, T.meaning x ↔ ∃ t ∈ ts, Holds t x

theorem modelsCheck_value (T : Truth) (ts : List (Term T.arity)) :
    modelsCheck T ts = true ↔ Represents T ts := by
  simp only [modelsCheck,List.all_eq_true,List.mem_finRange,true_implies,beq_iff_eq]
  constructor
  · intro h x
    obtain ⟨i,rfl⟩ := (inputRow_bijective T.arity).surjective x
    rw [meaning_index,← h i,List.any_eq_true]
    simp only [termCheck_value]
  · intro h i
    apply Bool.eq_iff_iff.mpr
    rw [List.any_eq_true,← meaning_index T i,h]
    simp only [termCheck_value]

def candidates (T : Truth) : List (List (Term T.arity)) :=
  (List.range (2^T.arity+1)).bind (planPool (termPool T.arity))

def bestPlan (T : Truth) : List (List (Term T.arity)) → Option (List (Term T.arity))
  | [] => none
  | p::ps =>
    let rest := bestPlan T ps
    if modelsCheck T p then
      match rest with
      | none => some p
      | some q => if p.length ≤ q.length then some p else some q
    else rest

def IsBest (T : Truth) (cs : List (List (Term T.arity))) :
    Option (List (Term T.arity)) → Prop
  | none => ∀ p ∈ cs, ¬Represents T p
  | some p => p ∈ cs ∧ Represents T p ∧ ∀ q ∈ cs, Represents T q → p.length ≤ q.length

theorem bestPlan_correct (T : Truth) (cs : List (List (Term T.arity))) :
    IsBest T cs (bestPlan T cs) := by
  induction cs with
  | nil => simp [bestPlan,IsBest]
  | cons p ps ih =>
    unfold bestPlan
    by_cases h : modelsCheck T p = true
    · have hp := (modelsCheck_value ..).mp h
      rw [if_pos h]
      cases he : bestPlan T ps with
      | none =>
        rw [he] at ih
        refine ⟨List.mem_cons_self ..,hp,?_⟩
        intro a ha hf
        rcases List.mem_cons.mp ha with rfl|ha
        · exact le_rfl
        · exact (ih a ha hf).elim
      | some q =>
        rw [he] at ih
        obtain ⟨hq,hq',hm⟩ := ih
        change IsBest T (p::ps) (if p.length ≤ q.length then some p else some q)
        by_cases hle : p.length ≤ q.length
        · rw [if_pos hle]
          refine ⟨List.mem_cons_self ..,hp,?_⟩
          intro a ha hf
          rcases List.mem_cons.mp ha with rfl|ha
          · exact le_rfl
          · exact hle.trans (hm a ha hf)
        · rw [if_neg hle]
          refine ⟨List.mem_cons_of_mem _ hq,hq',?_⟩
          intro a ha hf
          rcases List.mem_cons.mp ha with rfl|ha
          · exact (Nat.lt_of_not_ge hle).le
          · exact hm a ha hf
    · have hp : ¬Represents T p := fun hp => h ((modelsCheck_value ..).mpr hp)
      rw [if_neg h]
      cases he : bestPlan T ps with
      | none =>
        rw [he] at ih
        intro a ha hf
        rcases List.mem_cons.mp ha with rfl|ha
        · exact hp hf
        · exact ih a ha hf
      | some q =>
        rw [he] at ih
        obtain ⟨hq,hq',hm⟩ := ih
        refine ⟨List.mem_cons_of_mem _ hq,hq',?_⟩
        intro a ha hf
        rcases List.mem_cons.mp ha with rfl|ha
        · exact (hp hf).elim
        · exact hm a ha hf

private theorem list_dnf_exact {T : Truth} {k : ℕ} (h : DNF T.meaning k) :
    ∃ p : List (Term T.arity), p.length ≤ k ∧ Represents T p := by
  obtain ⟨r,hr,t,ht⟩ := h
  refine ⟨List.ofFn t,by simpa only [List.length_ofFn] using hr,?_⟩
  intro x
  rw [ht]
  simp only [List.mem_ofFn]
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨_,⟨i,rfl⟩,hi⟩
  · rintro ⟨a,⟨i,rfl⟩,hi⟩
    exact ⟨i,hi⟩

private theorem dnf_list {T : Truth} {p : List (Term T.arity)} (h : Represents T p) :
    DNF T.meaning p.length := by
  refine ⟨p.length,le_rfl,p.get,?_⟩
  intro x
  rw [h]
  constructor
  · rintro ⟨t,ht,hh⟩
    obtain ⟨i,rfl⟩ := List.get_of_mem ht
    exact ⟨i,hh⟩
  · rintro ⟨i,hi⟩
    exact ⟨p.get i,List.get_mem ..,hi⟩

def computeAnswer (bits : List Bool) : List Bool :=
  match readTruth bits with
  | none => []
  | some T => printDNF ((bestPlan T (candidates T)).getD [])

theorem computeAnswer_exact (T : Truth) :
    Printed T (computeAnswer T.bits) (Row.dnfOpt T.meaning) := by
  obtain ⟨o,ho,ho'⟩ := list_dnf_exact (Row.dnfOpt_feasible T.meaning)
  have hc : o ∈ candidates T := List.mem_bind.mpr ⟨o.length,
    List.mem_range.mpr ((ho.trans (Row.dnfOpt_le_table T.meaning)).trans_lt (Nat.lt_succ_self _)),
    planPool_complete _ o (fun a _ => termPool_complete a)⟩
  have hh := bestPlan_correct T (candidates T)
  cases hp : bestPlan T (candidates T) with
  | none =>
    rw [hp] at hh
    exact (hh o hc ho').elim
  | some p =>
    rw [hp] at hh
    obtain ⟨_,hrep,hmin⟩ := hh
    have he : p.length = Row.dnfOpt T.meaning :=
      le_antisymm ((hmin o hc ho').trans ho) (Row.dnfOpt_minimal (dnf_list hrep))
    refine ⟨p,he,?_,hrep⟩
    rw [computeAnswer,(readTruth_exact T.bits T).mpr rfl]
    simp only [hp,Option.getD_some]

def computedCatalogue (cap : ℕ) : Catalogue :=
  (keys cap).map (fun k => (k,computeAnswer k))

theorem computedCatalogue_exact (cap : ℕ) : ExactOn cap (computedCatalogue cap) := by
  intro T h
  exact ⟨computeAnswer T.bits,lookup_generated _ _ _ (small_key cap T h),computeAnswer_exact T⟩

end Grid.ApproxRun
