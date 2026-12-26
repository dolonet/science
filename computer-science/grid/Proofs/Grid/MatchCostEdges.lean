import Grid.MatchCostCompact

/-! Compact the input once before enumerating candidate triples. The
decoder uses mixed-radix labels, bounded list lookup and the original
two-ring-choice, three-literal, or padding test. -/
namespace Grid.MatchCost
open Finset ThreeMatching
open Complexity.ThreeSAT
variable {m k : ℕ}

def unpackPort (F : Formula m k) (U : List (Fin m))
    (hU : U = (used F).sort (· ≤ ·)) (i : Fin (portCount F)) : Port F :=
  let p : Fin (used F).card × Fin (k+1) := finProdFinEquiv.symm i
  let j : Fin U.length := ⟨p.1.val,by rw [hU,Finset.length_sort]; exact p.1.isLt⟩
  (⟨U.get j,by
    rw [← Finset.mem_sort (α:=Fin m) (· ≤ ·),← hU]
    exact List.get_mem _ _ j.isLt⟩,p.2)

theorem unpackPort_eq (F : Formula m k) (U : List (Fin m))
    (hU : U = (used F).sort (· ≤ ·)) (i : Fin (portCount F)) :
    unpackPort F U hU i = (portEquiv F).symm i := by
  subst U
  rfl

private theorem side_size (F : Formula m k) :
    portCount F+(k+(portCount F-k)) = width F := by
  have := clause_le_portCount F
  unfold width
  omega

def unpackSide (F : Formula m k) (U : List (Fin m))
    (hU : U = (used F).sort (· ≤ ·)) (i : Fin (width F)) : Side F :=
  match finSumFinEquiv.symm (finCongr (side_size F).symm i) with
  | .inl p => .inl (unpackPort F U hU p)
  | .inr v => .inr (finSumFinEquiv.symm v)

theorem unpackSide_eq (F : Formula m k) (U : List (Fin m))
    (hU : U = (used F).sort (· ≤ ·)) (i : Fin (width F)) :
    unpackSide F U hU i = (sideEquiv F).symm i := by
  change (match finSumFinEquiv.symm (finCongr (side_size F).symm i) with
    | .inl p => Sum.inl (unpackPort F U hU p)
    | .inr v => Sum.inr (finSumFinEquiv.symm v)) =
    Equiv.sumCongr (portEquiv F).symm finSumFinEquiv.symm
      (finSumFinEquiv.symm (finCongr (side_size F).symm i))
  generalize he : (finSumFinEquiv.symm (finCongr (side_size F).symm i) :
    Fin (portCount F) ⊕ Fin (k+(portCount F-k))) = z
  cases z with
  | inr j => rfl
  | inl v => exact congrArg Sum.inl (unpackPort_eq F U hU v)

def unpackToken (F : Formula m k) (U : List (Fin m))
    (hU : U = (used F).sort (· ≤ ·)) (i : Fin (width F)) : ThreeMatching.Token F :=
  let p : Fin (portCount F) × Fin 2 :=
    finProdFinEquiv.symm (finCongr (mul_comm 2 (portCount F)) i)
  (unpackPort F U hU p.1, finTwoEquiv p.2)

theorem unpackToken_eq (F : Formula m k) (U : List (Fin m))
    (hU : U = (used F).sort (· ≤ ·)) (i : Fin (width F)) :
    unpackToken F U hU i = (tokenEquiv F).symm i := by
  subst U
  rfl

def trial (F : Formula m k) (U : List (Fin m)) (hU : U = (used F).sort (· ≤ ·))
    (p : Triple (width F)) : Bool :=
  decide (Allowed F (unpackSide F U hU p.1) (unpackSide F U hU p.2.1)
    (unpackToken F U hU p.2.2))

theorem trial_true (F : Formula m k) (U : List (Fin m)) (hU : U = (used F).sort (· ≤ ·))
    (p : Triple (width F)) :
    trial F U hU p = true ↔ p ∈ labelledEdges F := by
  obtain ⟨a,b,c⟩ := p
  rw [trial,decide_eq_true_eq,unpackSide_eq,unpackSide_eq,unpackToken_eq,mem_labelledEdges]

def candidates (a : ℕ) : List (Triple a) :=
  (List.finRange a).bind fun i =>
    (List.finRange a).bind fun j =>
      (List.finRange a).map fun h => (i,j,h)

theorem candidate_mem {a : ℕ} (p : Triple a) : p ∈ candidates a := by
  obtain ⟨i,j,h⟩ := p
  unfold candidates
  exact List.mem_bind.mpr ⟨i,List.mem_finRange i,List.mem_bind.mpr
    ⟨j,List.mem_finRange j,List.mem_map.mpr ⟨h,List.mem_finRange h,rfl⟩⟩⟩

private theorem bind_const_length {α β : Type} (L : List α) (f : α → List β)
    {K : ℕ} (hf : ∀ a, (f a).length = K) : (L.bind f).length = L.length * K := by
  rw [List.length_bind]
  simp [Function.comp_def,hf,List.map_const,List.sum_replicate]

theorem candidates_length (a : ℕ) : (candidates a).length = a^3 := by
  rw [candidates,bind_const_length _ _ (K:=a*a)]
  · simp [pow_succ,mul_assoc]
  · intro i
    rw [bind_const_length _ _ (K:=a)]
    · simp
    · simp

def accepted (F : Formula m k) : List (Triple (width F)) :=
  let U := (compact (occurrences F)).1
  (candidates (width F)).filter (trial F U (compact_occurrences F))

theorem accepted_eq (F : Formula m k) : (accepted F).toFinset = labelledEdges F := by
  ext p
  simp only [accepted,List.mem_toFinset,List.mem_filter,candidate_mem,true_and,trial_true]

theorem accepted_length (F : Formula m k) : (accepted F).length ≤ (width F)^3 := by
  exact (List.length_filter_le _ _).trans_eq (candidates_length _)

end Grid.MatchCost
