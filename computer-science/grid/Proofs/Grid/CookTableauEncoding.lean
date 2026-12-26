import Grid.CookTableauMachine

/-! Indexed clause families for a bounded computation history. The selected
instruction and head position determine a write, and all other cells copy. -/

namespace Grid.Complexity.CookTableau

def each (k : ℕ) (f : Fin k → WideCNF α) : WideCNF α := (List.finRange k).bind f

@[simp] theorem wide_append (x : α → Bool) (C D : WideCNF α) :
    wideSatisfies x (C ++ D) ↔ wideSatisfies x C ∧ wideSatisfies x D := by
  constructor
  · intro h
    exact ⟨fun c hc => h c (List.mem_append.mpr (Or.inl hc)),
      fun c hc => h c (List.mem_append.mpr (Or.inr hc))⟩
  · rintro ⟨h,k⟩ c hc
    exact (List.mem_append.mp hc).elim (h c) (k c)

@[simp] theorem wide_each (x : α → Bool) (k : ℕ) (f : Fin k → WideCNF α) :
    wideSatisfies x (each k f) ↔ ∀ i, wideSatisfies x (f i) := by
  constructor
  · intro h i c hc
    exact h c (List.mem_bind.mpr ⟨i,List.mem_finRange _,hc⟩)
  · intro h c hc
    obtain ⟨i,_,hi⟩ := List.mem_bind.mp hc
    exact h i c hi

@[simp] theorem wide_singleton (x : α → Bool) (c : List (Lit α)) :
    wideSatisfies x [c] ↔ ∃ l ∈ c, litTrue x l := by
  simp [wideSatisfies]

def oneHot {k : ℕ} (f : Fin k → α) : WideCNF α :=
  [(List.finRange k).map (fun i => (f i,true))] ++
    each k (fun i => each k (fun j => if i = j then [] else [[(f i,false),(f j,false)]]))

theorem oneHot_iff {k : ℕ} (x : α → Bool) (f : Fin k → α) :
    wideSatisfies x (oneHot f) ↔ ∃ i, ∀ j, x (f j) = true ↔ j = i := by
  rw [oneHot,wide_append,wide_singleton,wide_each]
  constructor
  · rintro ⟨⟨a,ha,ht⟩,hp⟩
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    refine ⟨i,fun j => ⟨fun hj => ?_,fun he => he.symm ▸ ht⟩⟩
    by_contra hn
    have hh := (wide_each x _ _).mp (hp j) i
    rw [if_neg hn,wide_singleton] at hh
    simp [List.mem_cons,litTrue,hj,show x (f i) = true from ht] at hh
  · rintro ⟨i,h⟩
    refine ⟨⟨(f i,true),List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩,(h i).mpr rfl⟩,?_⟩
    intro j
    apply (wide_each x _ _).mpr
    intro t
    split
    · simp [wideSatisfies]
    · rename_i hne
      rw [wide_singleton]
      by_cases hj : x (f j) = true
      · have ht : x (f t) = false := by
          apply (Bool.not_eq_true _).mp
          intro ht
          exact hne (((h j).mp hj).trans ((h t).mp ht).symm)
        exact ⟨(f t,false),by simp,ht⟩
      · exact ⟨(f j,false),by simp,(Bool.not_eq_true _).mp hj⟩

abbrev Variables (q a r T B : ℕ) : Type :=
  ((Fin (T+1) × Fin q) ⊕ (Fin (T+1) × Fin B)) ⊕
    ((Fin (T+1) × Fin B × Fin a) ⊕ (Fin T × Fin r))

abbrev stateVar {q a r T B : ℕ} (i : Fin (T+1)) (s : Fin q) : Variables q a r T B :=
  .inl (.inl (i,s))

abbrev headVar {q a r T B : ℕ} (i : Fin (T+1)) (p : Fin B) : Variables q a r T B :=
  .inl (.inr (i,p))

abbrev tapeVar {q a r T B : ℕ} (i : Fin (T+1)) (p : Fin B) (s : Fin a) : Variables q a r T B :=
  .inr (.inl (i,p,s))

abbrev choiceVar {q a r T B : ℕ} (i : Fin T) (k : Fin r) : Variables q a r T B :=
  .inr (.inr (i,k))

def baseVariables (q a r T B : ℕ) : ℕ :=
  ((T+1)*q+(T+1)*B)+((T+1)*(B*a)+T*r)

def variableNumber (q a r T B : ℕ) :
    Variables q a r T B ≃ Fin (baseVariables q a r T B) :=
  ((finProdFinEquiv.sumCongr finProdFinEquiv).trans finSumFinEquiv).sumCongr
    ((((Equiv.refl _).prodCongr finProdFinEquiv).trans finProdFinEquiv).sumCongr finProdFinEquiv
      |>.trans finSumFinEquiv) |>.trans finSumFinEquiv

def uniqueness (q a r T B : ℕ) : WideCNF (Variables q a r T B) :=
  each (T+1) (fun i => oneHot (@stateVar q a r T B i) ++ oneHot (@headVar q a r T B i) ++
    each B (fun p => oneHot (@tapeVar q a r T B i p))) ++
      each T (fun i => oneHot (@choiceVar q a r T B i))

def endpoints (M : Machine q a r) (input : List (Fin a)) (T : ℕ) :
    WideCNF (Variables q a r T (band input.length T)) :=
  let c := M.boundedInitial input T
  [[(stateVar 0 c.state,true)],[(headVar 0 c.head,true)],
    [(stateVar (Fin.last T) M.accept,true)]] ++
      each (band input.length T) (fun p => [[(tapeVar 0 p (c.tape p),true)]])

def firesAt (M : Machine q a r) (n T : ℕ) (i : Fin T) (k : Fin r)
    (p : Fin (band n T)) : WideCNF (Variables q a r T (band n T)) :=
  let u := M.commands k
  let c := (choiceVar i k,false)
  let h := (headVar i.castSucc p,false)
  [[c,h,(tapeVar i.castSucc p u.read,true)],[c,h,(tapeVar i.succ p u.write,true)]] ++
    match movedPosition n T p u.motion with
    | none => [[c,h]]
    | some j => [[c,h,(headVar i.succ j,true)]]

def actionClauses (M : Machine q a r) (n T : ℕ) (i : Fin T) (k : Fin r) :
    WideCNF (Variables q a r T (band n T)) :=
  let u := M.commands k
  let c := (choiceVar i k,false)
  [[c,(stateVar i.castSucc u.source,true)],[c,(stateVar i.succ u.target,true)]] ++
    each (band n T) (firesAt M n T i k)

def copyClauses (q a r T B : ℕ) (i : Fin T) : WideCNF (Variables q a r T B) :=
  each B (fun p => each a (fun s =>
    [[(headVar i.castSucc p,true),(tapeVar i.castSucc p s,false),(tapeVar i.succ p s,true)]]))

def tableau (M : Machine q a r) (input : List (Fin a)) (T : ℕ) :
    WideCNF (Variables q a r T (band input.length T)) :=
  uniqueness q a r T (band input.length T) ++ endpoints M input T ++
    each T (fun i => each r (actionClauses M input.length T i) ++
      copyClauses q a r T (band input.length T) i)

@[simp] private theorem wide_nil (x : α → Bool) : wideSatisfies x [] := by
  intro _ h
  cases h

@[simp] private theorem wide_cons (x : α → Bool) (c : List (Lit α)) (cs : WideCNF α) :
    wideSatisfies x (c :: cs) ↔ (∃ l ∈ c, litTrue x l) ∧ wideSatisfies x cs := by
  constructor
  · intro h
    exact ⟨h _ (List.mem_cons_self _ _),fun a ha => h _ (List.mem_cons_of_mem _ ha)⟩
  · rintro ⟨h,k⟩ a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact h
    · exact k _ ha

@[simp] private theorem literals_nil (x : α → Bool) :
    ¬ (∃ l ∈ ([] : List (Lit α)), litTrue x l) := by
  rintro ⟨_,h,_⟩
  cases h

@[simp] private theorem literals_cons (x : α → Bool) (l : Lit α) (ls : List (Lit α)) :
    (∃ t ∈ l :: ls, litTrue x t) ↔ litTrue x l ∨ ∃ t ∈ ls, litTrue x t := by
  constructor
  · rintro ⟨t,ht,hh⟩
    rcases List.mem_cons.mp ht with rfl | ht
    · exact Or.inl hh
    · exact Or.inr ⟨t,ht,hh⟩
  · rintro (h|⟨t,ht,h⟩)
    · exact ⟨l,List.mem_cons_self _ _,h⟩
    · exact ⟨t,List.mem_cons_of_mem _ ht,h⟩

theorem uniqueness_spec (x : Variables q a r T B → Bool) :
    wideSatisfies x (uniqueness q a r T B) ↔
      (∀ i, (∃ v, ∀ j, x (stateVar i j) = true ↔ j = v) ∧
        (∃ v, ∀ j, x (headVar i j) = true ↔ j = v) ∧
        (∀ p, ∃ v, ∀ j, x (tapeVar i p j) = true ↔ j = v)) ∧
      (∀ i, ∃ v, ∀ j, x (choiceVar i j) = true ↔ j = v) := by
  simp only [uniqueness,wide_append,wide_each,oneHot_iff,and_assoc]

theorem endpoints_spec (M : Machine q a r) (input : List (Fin a)) (T : ℕ)
    (x : Variables q a r T (band input.length T) → Bool) :
    wideSatisfies x (endpoints M input T) ↔
      x (stateVar 0 (M.boundedInitial input T).state) = true ∧
      x (headVar 0 (M.boundedInitial input T).head) = true ∧
      x (stateVar (Fin.last T) M.accept) = true ∧
      ∀ p, x (tapeVar 0 p ((M.boundedInitial input T).tape p)) = true := by
  simp only [endpoints,wide_append,wide_each,wide_cons,wide_nil,literals_cons,literals_nil,or_false,and_true,and_assoc]
  simp only [literals_cons,literals_nil,or_false,litTrue,Prod.fst,Prod.snd]

def destination (x : Variables q a r T B → Bool) (i : Fin T) : Option (Fin B) → Prop
  | none => False
  | some p => x (headVar i.succ p) = true

private theorem firesAt_spec (M : Machine q a r) (n T : ℕ) (i : Fin T) (k : Fin r)
    (p : Fin (band n T)) (x : Variables q a r T (band n T) → Bool) :
    wideSatisfies x (firesAt M n T i k p) ↔
      (x (choiceVar i k) = true → x (headVar i.castSucc p) = true →
        x (tapeVar i.castSucc p (M.commands k).read) = true ∧
        x (tapeVar i.succ p (M.commands k).write) = true ∧
        destination x i (movedPosition n T p (M.commands k).motion)) := by
  cases hc : x (choiceVar i k) <;> cases hh : x (headVar i.castSucc p) <;>
    cases hm : movedPosition n T p (M.commands k).motion <;>
    simp only [firesAt,hm,destination,wide_append,wide_cons,wide_nil,literals_cons,literals_nil,
      or_false,and_true,litTrue,Prod.fst,Prod.snd,hc,hh] <;> simp [hc,hh,and_assoc]

theorem actionClauses_spec (M : Machine q a r) (n T : ℕ) (i : Fin T) (k : Fin r)
    (x : Variables q a r T (band n T) → Bool) :
    wideSatisfies x (actionClauses M n T i k) ↔
      (x (choiceVar i k) = true →
        x (stateVar i.castSucc (M.commands k).source) = true ∧
        x (stateVar i.succ (M.commands k).target) = true ∧
        ∀ p, x (headVar i.castSucc p) = true →
          x (tapeVar i.castSucc p (M.commands k).read) = true ∧
          x (tapeVar i.succ p (M.commands k).write) = true ∧
          destination x i (movedPosition n T p (M.commands k).motion)) := by
  cases hc : x (choiceVar i k) <;>
    simp only [actionClauses,wide_append,wide_each,firesAt_spec,wide_cons,wide_nil,literals_cons,
      literals_nil,or_false,and_true,litTrue,Prod.fst,Prod.snd,hc] <;> simp [hc,and_assoc]

theorem copyClauses_spec (q a r T B : ℕ) (i : Fin T)
    (x : Variables q a r T B → Bool) :
    wideSatisfies x (copyClauses q a r T B i) ↔
      ∀ p s, x (headVar i.castSucc p) = false → x (tapeVar i.castSucc p s) = true →
        x (tapeVar i.succ p s) = true := by
  simp only [copyClauses,wide_each]
  apply forall_congr' (fun p => forall_congr' (fun s => ?_))
  cases hh : x (headVar i.castSucc p) <;> cases ht : x (tapeVar i.castSucc p s) <;>
    simp only [wide_cons,wide_nil,literals_cons,literals_nil,or_false,and_true,litTrue,
      Prod.fst,Prod.snd,hh,ht] <;> simp [hh,ht]

end Grid.Complexity.CookTableau
