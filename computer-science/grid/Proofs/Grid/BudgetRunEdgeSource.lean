import Grid.BudgetRunEdges

/-! Connect the prepared layout and sparse address list to the exact
three-matching instance before enumerating its numeric labels. -/
namespace Grid.BudgetRun
open MatchCost Pipeline.Binary Complexity.CookTableau Complexity.ThreeSAT ThreeMatching Finset

abbrev sourceFormula (cs : List WordClause) :
    Formula (upper (cs.map rawWordClause)) (cs.map rawWordClause).length :=
  inputFormula (cs.map rawWordClause)

theorem sourceClause (cs : List WordClause) (j : Fin (cs.map rawWordClause).length) :
    (cs.map rawWordClause).get? j.val = some (Pipeline.eraseClause (sourceFormula cs j)) := by
  rw [List.get?_eq_get j.isLt]
  rfl

private theorem numericOccurrences (cs : List RawClause) :
    (occurrences (inputFormula cs)).map Fin.val = cs.bind (fun c => [c.1.1,c.2.1.1,c.2.2.1]) := by
  rw [occurrences,List.bind_map]
  conv_rhs => rw [← List.finRange_map_get cs,List.map_bind]
  apply congrArg ((List.finRange cs.length).bind)
  funext j
  simp only [Function.comp_def,List.map_cons,List.map_nil,inputFormula]

theorem occurrenceWords_value (cs : List WordClause) :
    (occurrenceWords cs).value.map value = (occurrences (sourceFormula cs)).map Fin.val := by
  rw [numericOccurrences]
  simp only [occurrenceWords,Scan.bind_value,List.map_bind,List.bind_map]
  apply congrArg (List.bind cs)
  funext c
  rfl

private theorem insertFinValues (x : Fin m) (xs : List (Fin m)) :
    (List.orderedInsert (· ≤ ·) x xs).map Fin.val =
      List.orderedInsert (· ≤ ·) x.val (xs.map Fin.val) := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    by_cases h : x ≤ y
    · have hp : x.val ≤ y.val := h
      simp [List.orderedInsert,h,hp]
    · have hp : ¬x.val ≤ y.val := h
      simp [List.orderedInsert,h,hp,ih]

private theorem compactFinValues (xs : List (Fin m)) :
    (compact xs).1.map Fin.val = (compact (xs.map Fin.val)).1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hm : x.val ∈ (compact (List.map Fin.val xs)).1 ↔ x ∈ (compact xs).1 := by
      rw [← ih,List.mem_map]
      exact ⟨fun ⟨z,hz,hz'⟩ => Fin.ext hz' ▸ hz,fun h => ⟨x,h,rfl⟩⟩
    simp only [compact,List.map_cons]
    by_cases h : x ∈ (compact xs).1
    · simp [h,hm,ih]
    · simp [h,hm,ih,insertFinValues]

theorem prepareEdgeMetadata_vars (cs : List WordClause) :
    let F := sourceFormula cs
    (prepareEdgeMetadata cs).value.varWords.map value = ((used F).sort (· ≤ ·)).map Fin.val := by
  simp only [prepareEdgeMetadata,compactWords_value,occurrenceWords_value,← compactFinValues,compact_occurrences]

theorem prepareEdgeMetadata_exact (cs : List WordClause) :
    let F := sourceFormula cs
    let E := (prepareEdgeMetadata cs).value
    value E.clauseCount = (cs.map rawWordClause).length ∧
      value E.ringSize = (cs.map rawWordClause).length+1 ∧
      value E.ports = portCount F ∧ value E.side = width F := by
  let F := sourceFormula cs
  let E := (prepareEdgeMetadata cs).value
  have H := prepareEdgeMetadata_values cs
  have hv := congrArg List.length (prepareEdgeMetadata_vars cs)
  simp only [List.length_map,Finset.length_sort] at hv
  change E.varWords.length = (used F).card at hv
  simp only [List.length_map]
  refine ⟨H.1,H.2.1,?_,?_⟩
  · rw [H.2.2.1,hv]
    simp only [portCount,List.length_map]
  · rw [H.2.2.2,H.2.2.1,hv]
    simp only [width,portCount,List.length_map]

def castTriple {a b : ℕ} (h : a = b) (p : Triple a) : Triple b := h ▸ p

theorem castTriple_values {a b : ℕ} (h : a = b) (p : Triple a) :
    (castTriple h p).1.val = p.1.val ∧ (castTriple h p).2.1.val = p.2.1.val ∧
      (castTriple h p).2.2.val = p.2.2.val := by subst b; exact ⟨rfl,rfl,rfl⟩

theorem map_candidates (a b : ℕ) (h : a = b) :
    (candidates a).map (castTriple h) = candidates b := by
  subst b
  exact List.map_id' _

def visitTriple (E : EdgeMetadata) (cs : List WordClause) (p : Triple (value E.side)) : Bool × ℕ :=
  let a := signedCountTo p.1.val
  let b := signedCountTo p.2.1.val
  let c := signedCountTo p.2.2.val
  let check := bitTrial E cs a.value b.value c.value
  (check.value,a.visits+b.visits+c.visits+check.visits+4)

private theorem bindSingle {α β : Type} (xs : List α) (f : α → β) :
    xs.bind (fun x => [f x]) = xs.map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [List.cons_bind,ih]

def candidatesScan (a : ℕ) : Scan (List (Triple a)) :=
  Scan.each a fun i => Scan.each a fun j => Scan.each a fun k => ⟨[(i,j,k)],3⟩

@[simp] theorem candidatesScan_value (a : ℕ) :
    (candidatesScan a).value = candidates a := by
  simp only [candidatesScan,Scan.each_value,candidates,bindSingle]

def candidatesCharge (A : ℕ) :=
  Scan.eachCharge A (Scan.eachCharge A (Scan.eachCharge A 4))

theorem candidatesScan_cost (A : ℕ) : (candidatesScan A).visits ≤ candidatesCharge A :=
  (Scan.visits_le_total _).trans (Scan.each_total _ _ _ (fun _ =>
    Scan.each_total _ _ _ (fun _ => Scan.each_total _ _ _ (fun _ => le_rfl))))

def checkTriples (cs : List WordClause) (E : EdgeMetadata) :
    List (Triple (value E.side)) × ℕ :=
  let source := candidatesScan (value E.side)
  let tested := filterScan (visitTriple E cs) source.value
  (tested.1,tested.2+source.visits)

def bitEdges (cs : List WordClause) :
    Scan ((E : EdgeMetadata) × List (Triple (value E.side))) :=
  let prep := prepareEdgeMetadata cs
  let checked := checkTriples cs prep.value
  ⟨⟨prep.value,checked.1⟩,prep.visits+checked.2+1⟩

private theorem mapFilter {α β : Type} (xs : List α) (f : α → β)
    (p : α → Bool) (q : β → Bool) (h : ∀ a, p a = q (f a)) :
    (xs.filter p).map f = (xs.map f).filter q := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.filter_cons,List.map_cons,List.filter_cons,← h a]
    split <;> simp [ih]

theorem bitEdges_cast_value (cs : List WordClause) :
    let h := (prepareEdgeMetadata_exact cs).2.2.2
    ((bitEdges cs).value.2.map (castTriple h)) = accepted (sourceFormula cs) := by
  let F := sourceFormula cs
  let E := (prepareEdgeMetadata cs).value
  let U := (compact (occurrences F)).1
  let h := (prepareEdgeMetadata_exact cs).2.2.2
  have hU : U = (used F).sort (· ≤ ·) := compact_occurrences F
  have hV : E.varWords.map value = U.map Fin.val := (prepareEdgeMetadata_vars cs).trans
    (congrArg (fun l => l.map Fin.val) hU).symm
  have hP := (prepareEdgeMetadata_exact cs).2.2.1
  have hR := (prepareEdgeMetadata_exact cs).2.1
  have hK := (prepareEdgeMetadata_exact cs).1
  have hPoint (p : Triple (value E.side)) :
      (visitTriple E cs p).1 = trial F U hU (castTriple h p) := by
    have H := castTriple_values h p
    have hb := bitTrial_equiv E cs F U hU hV hR hP hK (sourceClause cs)
      (castTriple h p).1 (castTriple h p).2.1 (castTriple h p).2.2
      (signedCountTo p.1.val).value (signedCountTo p.2.1.val).value (signedCountTo p.2.2.val).value
      ((signedCountTo_value _).trans H.1.symm) ((signedCountTo_value _).trans H.2.1.symm)
      ((signedCountTo_value _).trans H.2.2.symm)
    exact hb
  have H := mapFilter (candidates (value E.side)) (castTriple h)
    (fun p => (visitTriple E cs p).1) (trial F U hU) hPoint
  rw [map_candidates _ _ h] at H
  simp only [bitEdges,checkTriples,candidatesScan_value,filterScan_value]
  exact H

end Grid.BudgetRun
