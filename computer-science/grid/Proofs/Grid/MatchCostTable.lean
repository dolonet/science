import Grid.MatchCostEdges

/-! Explicit list scans for the incidence words, the parity gadget and
the hole budget. These scans do not invoke a satisfiability test. -/
namespace Grid.MatchCost
open Finset ThreeMatching Tripartite
open Complexity.ThreeSAT
variable {n m k : ℕ}

def slotCode (n : ℕ) : Slots n ≃ Fin (6*codeWidth n) :=
  let pair := (Equiv.prodCongr (Equiv.refl (Fin (codeWidth n))) finTwoEquiv.symm).trans finProdFinEquiv
  ((Equiv.prodCongr (Equiv.refl (Fin 3)) pair).trans finProdFinEquiv).trans
    (finCongr (by ring))

def slots (n : ℕ) : List (Slots n) :=
  (List.finRange (6*codeWidth n)).map (slotCode n).symm

theorem slots_all (j : Slots n) : j ∈ slots n :=
  List.mem_map.mpr ⟨slotCode n j,List.mem_finRange _,Equiv.symm_apply_apply ..⟩

theorem slots_length (n : ℕ) : (slots n).length = 6*codeWidth n := by
  simp [slots]

def setLists {a : ℕ} (L : List (Triple a)) : List (List (Fin (3*a))) :=
  L.map (fun p => [finProdFinEquiv (0,p.1),finProdFinEquiv (1,p.2.1),finProdFinEquiv (2,p.2.2)])

def setsOf (L : List (List (Fin n))) : Finset (Finset (Fin n)) :=
  (L.map List.toFinset).toFinset

theorem setLists_eq {a : ℕ} (L : List (Triple a)) :
    setsOf (setLists L) = tripartiteSets L.toFinset := by
  ext S
  simp only [setsOf,setLists,List.map_map,List.mem_toFinset,List.mem_map,Function.comp_def,
    tripartiteSets,mem_image]
  apply exists_congr
  intro t
  apply and_congr_right
  intro _
  have hh : [finProdFinEquiv (0,t.1),finProdFinEquiv (1,t.2.1),
      finProdFinEquiv (2,t.2.2)].toFinset = blockSet t := by
    simp [blockSet,vertexSet]
  rw [hh]

theorem setLists_length {a : ℕ} (L : List (Triple a)) : (setLists L).length = L.length := by
  simp [setLists]

theorem setLists_row_length {a : ℕ} (L : List (Triple a))
    (S : List (Fin (3*a))) (h : S ∈ setLists L) : S.length = 3 := by
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
  rfl

def checkCover (L : List (List (Fin n))) : Bool :=
  (List.finRange n).all fun v => L.any fun S => S.any fun z => z == v

def checkPoint (part : Fin n → Fin 3) (x : Word (Slots n)) : Bool :=
  (List.finRange n).any (fun v => (slots n).all (fun j => x j == blockPoint part v j))

def checkAllowed (part : Fin n → Fin 3) (L : List (List (Fin n))) (x : Word (Slots n)) : Bool :=
  L.any (fun S => (slots n).all (fun j => !(x j) || S.any (fun v => blockPoint part v j)))

def checkHole (part : Fin n → Fin 3) (L : List (List (Fin n))) (x : Word (Slots n)) : Bool :=
  checkAllowed part L x && !checkPoint part x

theorem checkCover_eq (L : List (List (Fin n))) :
    checkCover L = coversUniverse (setsOf L) := by
  apply Bool.eq_iff_iff.mpr
  rw [coversUniverse_correct]
  simp only [checkCover,List.all_eq_true,List.mem_finRange,true_implies,List.any_eq_true,
    beq_iff_eq,UniverseCovered,setsOf,List.mem_toFinset,List.mem_map]
  constructor
  · intro h v
    obtain ⟨S,hS,z,hz,rfl⟩ := h v
    exact ⟨S.toFinset,⟨S,hS,rfl⟩,List.mem_toFinset.mpr hz⟩
  · intro h v
    obtain ⟨_,⟨S,hS,rfl⟩,hv⟩ := h v
    exact ⟨S,hS,v,List.mem_toFinset.mp hv,rfl⟩

theorem checkPoint_eq (part : Fin n → Fin 3) (x : Word (Slots n)) :
    checkPoint part x = isPoint part x := by
  apply Bool.eq_iff_iff.mpr
  simp only [checkPoint,isPoint,decide_eq_true_eq,List.any_eq_true,List.mem_finRange,true_and,
    List.all_eq_true,slots_all,true_implies,beq_iff_eq]
  exact exists_congr (fun _ => ⟨funext,congrFun⟩)

theorem checkAllowed_eq (part : Fin n → Fin 3) (L : List (List (Fin n))) (x : Word (Slots n)) :
    checkAllowed part L x = isAllowed part (setsOf L) x := by
  apply Bool.eq_iff_iff.mpr
  simp only [checkAllowed,isAllowed,decide_eq_true_eq,List.any_eq_true,List.all_eq_true,
    slots_all,true_implies,edgeWord,setsOf,List.mem_toFinset,List.mem_map, Bool.or_eq_true,
    Bool.not_eq_true,Bool.eq_false_iff]
  constructor
  · rintro ⟨S,hS,h⟩
    refine ⟨S.toFinset,⟨S,hS,rfl⟩,fun j hj => ?_⟩
    simpa only [List.mem_toFinset] using (h j).resolve_left (by simp [hj])
  · rintro ⟨_,⟨S,hS,rfl⟩,h⟩
    refine ⟨S,hS,fun j => or_iff_not_imp_left.mpr (fun hj => ?_)⟩
    simpa only [List.mem_toFinset] using h j (by simpa using hj)

theorem checkHole_eq (part : Fin n → Fin 3) (L : List (List (Fin n))) (x : Word (Slots n)) :
    checkHole part L x = isHole part (setsOf L) x := by
  rw [checkHole,isHole,checkPoint_eq,checkAllowed_eq]

private theorem slots_nodup (n : ℕ) : (slots n).Nodup :=
  (List.nodup_finRange _).map (slotCode n).symm.injective

private theorem count_all {α : Type} [Fintype α] [DecidableEq α] (L : List α)
    (h : L.Nodup) (ha : ∀ a, a ∈ L) (p : α → Bool) :
    L.countP p = (univ.filter (fun a => p a = true)).card := by
  have hn := (List.Nodup.filter p h)
  rw [List.countP_eq_length_filter,← List.toFinset_card_of_nodup hn,List.toFinset_filter]
  congr 1
  ext a
  simp [ha]

def checkParity (x : Word (Slots n)) : Bool :=
  decide (((slots n).countP x) % 2 = 1)

theorem checkParity_eq (x : Word (Slots n)) : checkParity x = parity x := by
  unfold checkParity parity black
  rw [count_all _ (slots_nodup n) slots_all]

def tableBit (part : Fin n → Fin 3) (L : List (List (Fin n)))
    (y : Word (Guarded (Slots n))) : Bool :=
  (checkAllowed part L (inside y) && y (.inr false) && y (.inr true)) ||
    (checkHole part L (inside y) &&
      (y (.inr false) == checkParity (inside y)) &&
      (y (.inr true) == !checkParity (inside y)))

theorem tableBit_eq (part : Fin n → Fin 3) (L : List (List (Fin n)))
    (y : Word (Guarded (Slots n))) :
    tableBit part L y = bitTable part (setsOf L) y := by
  simp only [tableBit,bitTable,checkAllowed_eq,checkHole_eq,checkParity_eq]


def holeWords (n : ℕ) : List (Word (Slots n)) :=
  (List.finRange (2^(6*codeWidth n))).map (fun r => inputRow _ r ∘ slotCode n)

theorem holeWords_length (n : ℕ) : (holeWords n).length = 2^(6*codeWidth n) := by
  simp [holeWords]

private theorem holeWords_nodup (n : ℕ) : (holeWords n).Nodup := by
  apply List.Nodup.map _ (List.nodup_finRange _)
  intro a b h
  apply inputRow_injective (6*codeWidth n)
  funext i
  have hh := congrFun h ((slotCode n).symm i)
  simpa [Function.comp_def] using hh

private theorem holeWords_all (x : Word (Slots n)) : x ∈ holeWords n := by
  obtain ⟨r,hr⟩ := (inputRow_bijective (6*codeWidth n)).surjective (x ∘ (slotCode n).symm)
  apply List.mem_map.mpr
  refine ⟨r,List.mem_finRange r,?_⟩
  rw [hr]
  funext j
  simp [Function.comp_def]

def countHoles (part : Fin n → Fin 3) (L : List (List (Fin n))) : ℕ :=
  (holeWords n).countP (checkHole part L)

theorem countHoles_eq (part : Fin n → Fin 3) (L : List (List (Fin n))) :
    countHoles part L = countedHoles part (setsOf L) := by
  unfold countHoles countedHoles
  rw [count_all _ (holeWords_nodup n) holeWords_all]
  simp only [checkHole_eq]

def listed (part : Fin n → Fin 3) (L : List (List (Fin n))) (budget : ℕ) :
    Σ w : ℕ, (Complexity.Image w → Bool) × ℕ :=
  if checkCover L then
    ⟨outputWidth n, fun x => tableBit part L (x ∘ numericIndex n), budget+countHoles part L⟩
  else ⟨0,fun _ => true,0⟩

theorem listed_eq (part : Fin n → Fin 3) (L : List (List (Fin n))) (budget : ℕ) :
    listed part L budget = generated part (setsOf L) budget := by
  simp only [listed,generated,checkCover_eq,tableBit_eq,countHoles_eq]

def guardPacked (o : Σ w : ℕ, (Complexity.Image w → Bool) × ℕ) :
    Σ w : ℕ, (Complexity.Image w → Bool) × ℕ :=
  ⟨o.1+2, (fun x => x 0 && x (Fin.last (o.1+1)) && o.2.1 (Complexity.inside x)), o.2.2⟩

def guardedListed (F : Formula m k) : Σ w : ℕ, (Complexity.Image w → Bool) × ℕ :=
  guardPacked (listed blockPart (setLists (accepted F)) (width F))

theorem guardedListed_eq (F : Formula m k) : guardedListed F = generatedRow F := by
  apply congrArg guardPacked
  rw [listed_eq,setLists_eq,accepted_eq]

def printRows (o : Σ w : ℕ, (Complexity.Image w → Bool) × ℕ) : List Bool :=
  (List.finRange (2^o.1)).map fun r => o.2.1 (inputRow o.1 r)

def rowBits (F : Formula m k) : List Bool := printRows (guardedListed F)

theorem rowBits_eq (F : Formula m k) : rowBits F = generatedRowBits F :=
  congrArg printRows (guardedListed_eq F)

def run (bits : List Bool) : Option (List Bool × ℕ) :=
  (parseBits bits).map fun cs =>
    let F := inputFormula cs
    (rowBits F,(guardedListed F).2.2)

theorem run_exact {bits : List Bool} {cs : List RawClause} (h : parseBits bits = some cs) :
    run bits = some (generatedRowBits (inputFormula cs),(generatedRow (inputFormula cs)).2.2) := by
  unfold run
  rw [h]
  change some (rowBits (inputFormula cs),(guardedListed (inputFormula cs)).2.2) = _
  rw [rowBits_eq,guardedListed_eq]

end Grid.MatchCost
