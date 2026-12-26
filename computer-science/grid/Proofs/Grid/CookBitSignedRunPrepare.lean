import Grid.CookBitSignedRunHeader

/-! Preparation of every signed record, starting from the compiled clauses
and the actual header values. -/
namespace Grid.Pipeline.Binary
open Complexity.CookTableau Complexity.Stream Complexity.ThreeSAT

structure PreparedSigned where
  header : SignedHeader
  records : List WordRecord

def prepareSigned (out : BinaryClauses) : Scan PreparedSigned :=
  let m := out.arity
  let k := out.clauses.length
  let h := prepareSignedHeader m k
  let g := m+k+2
  let start := copySignedRecord .start h.value.vars h.value.terms [] [] [] []
  let guards := numberedSignedRecords (wordGuard h.value.vars h.value.terms) (List.replicate g ()) []
  let clauses := numberedSignedRecords (wordClauseRecord h.value.vars h.value.terms) out.clauses []
  ⟨⟨h.value,start.value :: guards.value ++ clauses.value⟩,
    h.visits+start.visits+guards.visits+clauses.visits+guards.value.length+g+5⟩

@[simp] theorem prepareSigned_header (out : BinaryClauses) :
    (prepareSigned out).value.header = (prepareSignedHeader out.arity out.clauses.length).value :=
  rfl

theorem prepareSigned_length (out : BinaryClauses) :
    (prepareSigned out).value.records.length = out.arity+2*out.clauses.length+3 := by
  simp only [prepareSigned,List.length_cons,List.length_append,numberedSignedRecords_length,
    List.length_replicate]
  omega

private theorem rawSignedRows {m : ℕ} (cs : List WordClause) (ds : List (Clause m))
    (hc : cs.map rawWordClause = ds.map eraseClause) :
    (List.finRange cs.length).map (fun i => rawSignedClause m cs.length (rawWordClause (cs.get i)) i.val) =
      (List.finRange ds.length).map (fun i => clauseRecord i (ds.get i)) := by
  have hn := congrArg List.length hc
  simp only [List.length_map] at hn
  apply List.ext_get
  · simp [hn]
  · intro j h₁ h₂
    simp only [List.get_map,List.get_finRange]
    have hj₁ : j < cs.length := by simpa using h₁
    have hj₂ : j < ds.length := by simpa using h₂
    have hv : rawWordClause (cs.get ⟨j,hj₁⟩) = eraseClause (ds.get ⟨j,hj₂⟩) := by
      have hh := congrArg (fun l => l.get? j) hc
      simp only [List.get?_map,List.get?_eq_get hj₁,List.get?_eq_get hj₂] at hh
      exact Option.some.inj hh
    rw [hv]
    change rawSignedClause m cs.length (eraseClause (ds.get ⟨j,hj₂⟩)) j =
      clauseRecord ⟨j,hj₂⟩ (ds.get ⟨j,hj₂⟩)
    rcases ds.get ⟨j,hj₂⟩ with ⟨x,y,z⟩
    simp [rawSignedClause,clauseRecord,eraseClause,eraseLit,hn]

theorem prepareSigned_records (out : BinaryClauses) (spec : ClauseStream)
    (ha : out.arity = spec.variableCount)
    (hc : out.clauses.map rawWordClause = spec.clauses.map eraseClause) :
    (prepareSigned out).value.records.map forgetRecord = recordsFormula spec.formula := by
  have hk := congrArg List.length hc
  simp only [List.length_map] at hk
  let h := (prepareSignedHeader out.arity out.clauses.length).value
  have hr := numberedSignedRecords_values (wordClauseRecord h.vars h.terms)
    (fun c j => rawSignedClause (value h.vars) (value h.terms) (rawWordClause c) j)
    (wordClauseRecord_value h.vars h.terms) out.clauses []
  have hm : value h.vars = spec.variableCount := (prepareSignedHeader_vars ..).trans ha
  have hn : value h.terms = out.clauses.length := prepareSignedHeader_terms ..
  simp only [value_nil,Nat.zero_add,hm,hn] at hr
  rw [rawSignedRows _ _ hc] at hr
  change ((copySignedRecord .start h.vars h.terms [] [] [] []).value ::
    (numberedSignedRecords (wordGuard h.vars h.terms) (List.replicate (out.arity+out.clauses.length+2) ()) []).value ++
    (numberedSignedRecords (wordClauseRecord h.vars h.terms) out.clauses []).value).map forgetRecord = _
  rw [List.map_append,List.map_cons,copySignedRecord_value,wordGuards_value,hr,recordsFormula,preamble]
  simp [forgetRecord,hm,hn,ha,hk,ClauseStream.formula]

def signedPrepareCharge (U : ℕ) : ℕ := signedHeaderCharge U+2*U*(28*U+18)+24*U+30

theorem prepareSigned_bounds (out : BinaryClauses) {U : ℕ} (h : out.arity+out.clauses.length+8 ≤ U)
    (hc : ∀ c ∈ out.clauses, clauseWordsFit U c) :
    (prepareSigned out).visits ≤ signedPrepareCharge U ∧
      ∀ a ∈ (prepareSigned out).value.records, ∀ r, (a.2 r).length ≤ U := by
  let m := out.arity
  let k := out.clauses.length
  let H := prepareSignedHeader m k
  let g := m+k+2
  let wf := wordGuard H.value.vars H.value.terms
  let cf := wordClauseRecord H.value.vars H.value.terms
  let S := copySignedRecord .start H.value.vars H.value.terms [] [] [] []
  let G := numberedSignedRecords wf (List.replicate g ()) []
  let C := numberedSignedRecords cf out.clauses []
  have hm : H.value.vars.length ≤ U := (signedCountTo_length m).trans (by dsimp only [m]; omega)
  have hk : H.value.terms.length ≤ U := (signedCountTo_length k).trans (by dsimp only [k]; omega)
  have h0 : ([] : List Bool).length ≤ U := Nat.zero_le U
  have hs : S.visits ≤ 18*U+13 ∧ ∀ r, (S.value.2 r).length ≤ U :=
    copySignedRecord_bounds .start hm hk h0 h0 h0 h0
  have hg := numberedSignedRecords_bounds wf (List.replicate g ()) []
    (show ([] : List Bool).length+(List.replicate g ()).length ≤ U by simp [g,m,k]; omega)
    (fun _ _ i hi => copySignedRecord_bounds .guard hm hk hi h0 h0 h0)
  have hcl := numberedSignedRecords_bounds cf out.clauses []
    (show ([] : List Bool).length+out.clauses.length ≤ U by simp only [List.length_nil,Nat.zero_add]; omega)
    (fun x hx i hi => copySignedRecord_bounds _ hm hk hi (hc x hx).1 (hc x hx).2.1 (hc x hx).2.2)
  have hh := prepareSignedHeader_cost m k U h
  have hg₂ : g ≤ U := by dsimp only [g,m,k]; omega
  have hk₂ : k ≤ U := by dsimp only [k]; omega
  have hvisG : G.visits ≤ U*(28*U+18)+1 := by
    refine hg.1.trans ?_
    rw [List.length_replicate]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hg₂) 1
  have hvisC : C.visits ≤ U*(28*U+18)+1 :=
    hcl.1.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hk₂) 1)
  have hlen : G.value.length = g := by simp [G,numberedSignedRecords_length]
  constructor
  · change H.visits+S.visits+G.visits+C.visits+G.value.length+g+5 ≤ signedPrepareCharge U
    unfold signedPrepareCharge
    change H.visits ≤ _ at hh
    rw [show 2*U*(28*U+18) = 2*(U*(28*U+18)) by rw [Nat.mul_assoc]]
    omega
  · intro a ha r
    change a ∈ S.value :: G.value ++ C.value at ha
    rcases List.mem_cons.mp ha with he|he
    · rw [he]
      exact hs.2 r
    · rcases List.mem_append.mp he with hi|hi
      · exact hg.2 a hi r
      · exact hcl.2 a hi r

end Grid.Pipeline.Binary
