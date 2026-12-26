import Grid.CookTableauCorrect

/-! The explicit width-three output and its polynomial bounds. -/

namespace Grid.Complexity.CookTableau
open ThreeSAT

private def Width (C : WideCNF α) (W : ℕ) : Prop := ∀ c ∈ C, c.length ≤ W

@[simp] private theorem width_append (A B : WideCNF α) (W : ℕ) :
    Width (A ++ B) W ↔ Width A W ∧ Width B W := by
  constructor
  · intro h
    exact ⟨fun c hc => h c (List.mem_append.mpr (Or.inl hc)),
      fun c hc => h c (List.mem_append.mpr (Or.inr hc))⟩
  · rintro ⟨h,k⟩ c hc
    exact (List.mem_append.mp hc).elim (h c) (k c)

@[simp] private theorem width_each (k : ℕ) (f : Fin k → WideCNF α) (W : ℕ) :
    Width (each k f) W ↔ ∀ i, Width (f i) W := by
  constructor
  · intro h i c hc
    exact h c (List.mem_bind.mpr ⟨i,List.mem_finRange _,hc⟩)
  · intro h c hc
    obtain ⟨i,_,hi⟩ := List.mem_bind.mp hc
    exact h i c hi

private theorem each_length_bound (k : ℕ) (f : Fin k → WideCNF α) {K : ℕ}
    (h : ∀ i, (f i).length ≤ K) : (each k f).length ≤ k*K :=
  (bind_length_le _ (fun i _ => h i)).trans_eq (by rw [List.length_finRange])

private theorem oneHot_width {k : ℕ} (f : Fin k → α) {W : ℕ}
    (hk : k ≤ W) (hW : 2 ≤ W) : Width (oneHot f) W := by
  rw [oneHot,width_append,width_each]
  refine ⟨?_,fun i => (width_each _ _ _).mpr ?_⟩
  · simp [Width,List.mem_cons,hk]
  · intro j
    split <;> simp [Width,hW]

private theorem oneHot_length {k : ℕ} (f : Fin k → α) :
    (oneHot f).length ≤ 1+k*k := by
  rw [oneHot,List.length_append]
  exact Nat.add_le_add_left (each_length_bound k _ (K:=k) (fun i => by
    exact (each_length_bound k _ (K:=1) (fun j => by split <;> simp)).trans_eq (Nat.mul_one _))) 1

def maxWidth (q a r B : ℕ) : ℕ := q+a+r+B+3

theorem tableau_width (M : Machine q a r) (input : List (Fin a)) (T : ℕ) :
    Width (tableau M input T) (maxWidth q a r (band input.length T)) := by
  let W := maxWidth q a r (band input.length T)
  have hW : 3 ≤ W := by dsimp only [W,maxWidth]; omega
  have hq : q ≤ W := by dsimp only [W,maxWidth]; omega
  have ha : a ≤ W := by dsimp only [W,maxWidth]; omega
  have hr : r ≤ W := by dsimp only [W,maxWidth]; omega
  have hB : band input.length T ≤ W := by dsimp only [W,maxWidth]; omega
  change Width (tableau M input T) W
  simp only [tableau,uniqueness,endpoints,width_append,width_each]
  refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
  · intro i
    exact ⟨⟨oneHot_width _ hq (by omega),oneHot_width _ hB (by omega)⟩,
      fun p => oneHot_width _ ha (by omega)⟩
  · intro i
    exact oneHot_width _ hr (by omega)
  · have h₁ : 1 ≤ W := by omega
    exact ⟨by simp [Width,h₁],fun p => by simp [Width,h₁]⟩
  · intro i
    constructor
    · intro k
      simp only [actionClauses,width_append,width_each]
      have h₂ : 2 ≤ W := by omega
      refine ⟨by simp [Width,h₂],fun p => ?_⟩
      unfold firesAt
      dsimp only
      rw [width_append]
      refine ⟨by simp [Width,hW],?_⟩
      split <;> simp [Width,hW,h₂]
    · simp only [copyClauses,width_each]
      intro p s
      simp [Width,hW]

def tableauBound (q a r T B : ℕ) : ℕ :=
  (T+1)*((1+q*q)+(1+B*B)+B*(1+a*a))+T*(1+r*r)+(3+B)+T*(r*(2+3*B)+B*a)

theorem tableau_length (M : Machine q a r) (input : List (Fin a)) (T : ℕ) :
    (tableau M input T).length ≤ tableauBound q a r T (band input.length T) := by
  let B := band input.length T
  have hu : (uniqueness q a r T B).length ≤
      (T+1)*((1+q*q)+(1+B*B)+B*(1+a*a))+T*(1+r*r) := by
    unfold uniqueness
    rw [List.length_append]
    exact Nat.add_le_add (each_length_bound _ _ (fun _ => by
      rw [List.length_append,List.length_append]
      exact Nat.add_le_add (Nat.add_le_add (oneHot_length _) (oneHot_length _))
        (each_length_bound _ _ (fun _ => oneHot_length _))))
      (each_length_bound _ _ (fun _ => oneHot_length _))
  have he : (endpoints M input T).length ≤ 3+B := by
    unfold endpoints
    rw [List.length_append]
    apply Nat.add_le_add_left
    calc
      _ ≤ B*1 := each_length_bound B
        (fun p => [[(@tapeVar q a r T B 0 p ((M.boundedInitial input T).tape p),true)]])
        (fun _ => le_rfl)
      _ = _ := Nat.mul_one _
  have hf (i : Fin T) (k : Fin r) (p : Fin B) : (firesAt M input.length T i k p).length ≤ 3 := by
    unfold firesAt
    dsimp only
    split <;> simp
  have ha (i : Fin T) (k : Fin r) : (actionClauses M input.length T i k).length ≤ 2+3*B := by
    unfold actionClauses
    rw [List.length_append,Nat.mul_comm 3 B]
    exact Nat.add_le_add_left (each_length_bound _ _ (hf i k)) 2
  have hc (i : Fin T) : (copyClauses q a r T B i).length ≤ B*a := by
    unfold copyClauses
    apply each_length_bound
    intro p
    calc
      _ ≤ a*1 := each_length_bound a
        (fun s => [[(@headVar q a r T B i.castSucc p,true),
          (@tapeVar q a r T B i.castSucc p s,false),(@tapeVar q a r T B i.succ p s,true)]])
        (fun _ => le_rfl)
      _ = _ := Nat.mul_one _
  unfold tableau tableauBound
  rw [List.length_append,List.length_append]
  exact Nat.add_le_add (Nat.add_le_add hu he) (each_length_bound _ _ (fun i => by
    rw [List.length_append]
    exact Nat.add_le_add (each_length_bound _ _ (ha i)) (hc i)))

/-- The clause list for an accepting history of exactly T transitions.
Its parameters are explicit, with no search over histories in the encoder. -/
def reduction (M : Machine q a r) (input : List (Fin a)) (T : ℕ) :=
  toThreeSAT (variableNumber q a r T (band input.length T)) (tableau M input T)
    (maxWidth q a r (band input.length T))
    (fun j => tableau_width M input T _ (List.get_mem _ _ j.isLt))

theorem reduction_correct (M : Machine q a r) (input : List (Fin a)) (T : ℕ) :
    Sat (reduction M input T) ↔ M.acceptsAt input T := by
  unfold reduction
  exact (toThreeSAT_iff _ _ _ _).trans ((tableau_iff M input T).trans (bounded_history_iff M input T))

theorem reduction_clause_bound (M : Machine q a r) (input : List (Fin a)) (T : ℕ) :
    let B := band input.length T
    let W := maxWidth q a r B
    (expand (tableau M input T) W
      (fun j => tableau_width M input T _ (List.get_mem _ _ j.isLt))).length ≤
      tableauBound q a r T B*(3*W+2) :=
  (expand_length _ _ _).trans (Nat.mul_le_mul_right _ (tableau_length M input T))

theorem reduction_variable_bound (M : Machine q a r) (input : List (Fin a)) (T : ℕ) :
    let B := band input.length T
    let W := maxWidth q a r B
    baseVariables q a r T B + (tableau M input T).length*(W+1) ≤
      baseVariables q a r T B + tableauBound q a r T B*(W+1) :=
  Nat.add_le_add_left (Nat.mul_le_mul_right _ (tableau_length M input T)) _

end Grid.Complexity.CookTableau
