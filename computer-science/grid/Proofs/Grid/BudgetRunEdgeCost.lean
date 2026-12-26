import Grid.BudgetRunTrial

/-! Charges for the binary candidate checker and its finite metadata. -/
namespace Grid.BudgetRun
open MatchCost Pipeline.Binary Complexity.CookTableau

def edgeMetadataCharge (W K : ℕ) :=
  compactWordCharge W (3*K)+2*(3*K*(30*K+4)+1)+wordPrice (3*K+1)+40*K+20

theorem prepareEdgeMetadata_cost (cs : List WordClause) {W : ℕ}
    (h : ∀ c ∈ cs, c.1.1.length ≤ W ∧ c.2.1.1.length ≤ W ∧ c.2.2.1.length ≤ W) :
    (prepareEdgeMetadata cs).visits ≤ edgeMetadataCharge W cs.length := by
  let K := cs.length
  let O := occurrenceWords cs
  let C := compactWords O.value
  let J := signedCountTo K
  let N := signedCountTo C.value.length
  let R := add true J.value []
  let P := multiply N.value R.value
  have hO : O.visits ≤ 9*K+1 := occurrenceWords_cost cs
  have ho : O.value.length = 3*K := occurrenceWords_length cs
  have hC : C.visits ≤ compactWordCharge W (3*K) := by
    have H := compactWords_cost O.value (occurrenceWords_fit cs h)
    rw [ho] at H
    exact H
  have hc : C.value.length ≤ 3*K := (compactWords_length O.value).trans_eq ho
  have hj : J.value.length ≤ K := signedCountTo_length K
  have hn : N.value.length ≤ C.value.length := signedCountTo_length C.value.length
  have hR := add_visits true J.value []
  have hr := add_length true J.value []
  have hl : R.value.length ≤ 3*K+1 := by
    change (add true J.value []).value.length ≤ _
    simp only [List.length_nil,Nat.max_zero] at hr
    omega
  have hP : P.visits ≤ wordPrice (3*K+1) :=
    (primitives_bounded N.value R.value (hn.trans (hc.trans (Nat.le_succ _))) hl).2.2.1
  have hJ : J.visits ≤ 3*K*(30*K+4)+1 := (signedCountTo_cost K).trans
    (Nat.add_le_add_right (Nat.mul_le_mul (by omega) (by omega)) 1)
  have hN : N.visits ≤ 3*K*(30*K+4)+1 := (signedCountTo_cost C.value.length).trans
    (Nat.add_le_add_right (Nat.mul_le_mul hc (by omega)) 1)
  change R.visits ≤ 10*(J.value.length+0)+2 at hR
  change O.visits+C.visits+J.visits+N.visits+R.visits+P.visits+K+C.value.length+5 ≤ edgeMetadataCharge W K
  unfold edgeMetadataCharge
  omega

inductive SideFits (U : ℕ) : BitSide → Prop
  | port {p : BitPort} (h₁ : p.1.length ≤ U) (h₂ : p.2.length ≤ U) : SideFits U (.inl p)
  | clause {q : List Bool} (h : q.length ≤ U) : SideFits U (.inr (.inl q))
  | pad {q : List Bool} (h : q.length ≤ U) : SideFits U (.inr (.inr q))

theorem readBinaryIndex_member (xs : List α) (word : List Bool) (x : α)
    (h : (readBinaryIndex xs word).value = some x) : x ∈ xs := by
  rw [readBinaryIndex_value] at h
  exact List.get?_mem h

private theorem divide_quot_len (xs d : List Bool) :
    (divide xs d).value.quotient.length ≤ xs.length := by
  have H (ys : List Bool) : (divideCore d ys).value.quotient.length = ys.length := by
    induction ys with
    | nil => rfl
    | cons y ys ih => simp only [divideCore]; split <;> simp [ih]
  unfold divide
  dsimp only
  split
  · exact (H xs).le
  · exact Nat.zero_le _

private theorem divide_rem_len (xs d : List Bool) :
    (divide xs d).value.remainder.length ≤ xs.length+d.length := by
  unfold divide
  dsimp only
  split
  · exact divideCore_length d xs
  · exact Nat.le_add_right _ _

def portCharge (U M : ℕ) := U*(44*U+6)+2*U+3+M*(44*U+25)+3

theorem bitPort_bounds (E : EdgeMetadata) (label : List Bool) {U : ℕ}
    (hU : 1 ≤ U) (hl : label.length ≤ U) (hr : E.ringSize.length ≤ U)
    (hv : ∀ w ∈ E.varWords, w.length ≤ U) :
    (bitPort E label).visits ≤ portCharge U E.varWords.length ∧
      ∀ p, (bitPort E label).value = some p → p.1.length ≤ U ∧ p.2.length ≤ 2*U := by
  let d := divide label E.ringSize
  let R := readBinaryIndex E.varWords d.value.quotient
  have hd := divide_visits label E.ringSize
  have hq := (divide_quot_len label E.ringSize).trans hl
  have hs := divide_rem_len label E.ringSize
  have hrd := readBinaryIndex_cost E.varWords d.value.quotient hq hU
  have hD : d.visits ≤ U*(44*U+6)+2*U+3 := hd.trans (by
    exact Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul hl (by omega)) (by omega)) 3)
  constructor
  · change d.visits+R.visits+2 ≤ portCharge U E.varWords.length
    change R.visits ≤ _ at hrd
    unfold portCharge
    omega
  · intro p hp
    change R.value.map (fun v => (v,d.value.remainder)) = some p at hp
    obtain ⟨w,hw,rfl⟩ := Option.map_eq_some'.mp hp
    exact ⟨hv w (readBinaryIndex_member _ _ _ hw),hs.trans (by omega)⟩

def sideCharge (U M : ℕ) := portCharge U M+44*U+6

theorem bitSide_bounds (E : EdgeMetadata) (label : List Bool) {U : ℕ}
    (hU : 1 ≤ U) (hl : label.length ≤ U) (hr : E.ringSize.length ≤ U)
    (hp : E.ports.length ≤ U) (hk : E.clauseCount.length ≤ U)
    (hv : ∀ w ∈ E.varWords, w.length ≤ U) :
    (bitSide E label).visits ≤ sideCharge U E.varWords.length ∧
      ∀ p, (bitSide E label).value = some p → SideFits (2*U) p := by
  let d := subtract false label E.ports
  let e := subtract false d.value.word E.clauseCount
  have hd : d.visits ≤ 22*U+1 := (subtract_visits false label E.ports).trans (by omega)
  have he : d.value.word.length ≤ U := (subtract_length false label E.ports).trans_le (max_le hl hp)
  have hE : e.visits ≤ 22*U+1 := (subtract_visits false d.value.word E.clauseCount).trans (by omega)
  have hF : e.value.word.length ≤ U := (subtract_length false d.value.word E.clauseCount).trans_le (max_le he hk)
  have hport := bitPort_bounds E label hU hl hr hv
  unfold bitSide
  dsimp only
  split
  · refine ⟨?_ ,?_⟩
    · have _H := hport.1
      change d.visits+(bitPort E label).visits+2 ≤ sideCharge U E.varWords.length
      unfold sideCharge
      omega
    · intro p h
      obtain ⟨q,hq,rfl⟩ := Option.map_eq_some'.mp h
      obtain ⟨ha,hb⟩ := hport.2 q hq
      exact .port (ha.trans (by omega)) hb
  · refine ⟨by change d.visits+e.visits+3 ≤ _; unfold sideCharge; omega,?_⟩
    intro p h
    have H := Option.some.inj h
    subst p
    change SideFits (2*U) (.inr (if e.value.borrow then .inl d.value.word else .inr e.value.word))
    split
    · exact .clause (he.trans (by omega))
    · exact .pad (hF.trans (by omega))

theorem bitToken_bounds (E : EdgeMetadata) (label : List Bool) {U : ℕ}
    (hU : 1 ≤ U) (hl : label.length ≤ U) (hr : E.ringSize.length ≤ U)
    (hv : ∀ w ∈ E.varWords, w.length ≤ U) :
    (bitToken E label).visits ≤ portCharge U E.varWords.length+2 ∧
      ∀ p, (bitToken E label).value = some p → p.1.1.length ≤ 2*U ∧ p.1.2.length ≤ 2*U := by
  have H := bitPort_bounds E label.tail hU ((by rw [List.length_tail]; exact Nat.sub_le _ _ : label.tail.length ≤ label.length).trans hl) hr hv
  refine ⟨Nat.add_le_add_right H.1 2,?_⟩
  intro p h
  obtain ⟨q,hq,rfl⟩ := Option.map_eq_some'.mp h
  have hb := H.2 q hq
  exact ⟨hb.1.trans (by omega),hb.2⟩

theorem bitRingStep_bounds (k j : List Bool) (take : Bool) {U : ℕ}
    (hk : k.length ≤ U) (hj : j.length ≤ U) :
    (bitRingStep k take j).visits ≤ 54*U+9 ∧ (bitRingStep k take j).value.length ≤ U+1 := by
  have hE := equal_visits j k
  have hA := add_visits true j []
  have hL := add_length true j []
  simp only [List.length_nil,Nat.max_zero,Nat.add_zero] at hA hL
  unfold bitRingStep
  split
  · dsimp only
    split <;> simp only [List.length_nil] <;> constructor <;> dsimp only <;> omega
  · exact ⟨by dsimp only; omega,hj.trans (Nat.le_succ _)⟩

theorem bitClauseHas_cost (word : List Bool) (sign : Bool) (c : WordClause) {U : ℕ}
    (hw : word.length ≤ U) (hc : c.1.1.length ≤ U ∧ c.2.1.1.length ≤ U ∧ c.2.2.1.length ≤ U) :
    (bitClauseHas word sign c).visits ≤ 132*U+23 := by
  obtain ⟨h₁,h₂,h₃⟩ := hc
  have hA := equal_visits word c.1.1
  have hB := equal_visits word c.2.1.1
  have hC := equal_visits word c.2.2.1
  simp only [bitClauseHas]
  omega

def allowedEdgeCharge (U K : ℕ) := K*(44*U+25)+300*U+70

theorem bitEdgeAllowed_cost (E : EdgeMetadata) (cs : List WordClause) (a b : BitSide) (c : BitToken)
    {U : ℕ} (hU : 1 ≤ U) (hk : E.clauseCount.length ≤ U)
    (hcs : ∀ c ∈ cs, c.1.1.length ≤ U ∧ c.2.1.1.length ≤ U ∧ c.2.2.1.length ≤ U)
    (ha : SideFits U a) (hb : SideFits U b) (hc : c.1.1.length ≤ U ∧ c.1.2.length ≤ U) :
    (bitEdgeAllowed E cs a b c).visits ≤ allowedEdgeCharge U cs.length := by
  have hN : 0 ≤ cs.length*(44*U+25) := Nat.zero_le _
  obtain ⟨hc₁,hc₂⟩ := hc
  cases ha <;> cases hb <;> try (change 1 ≤ _; unfold allowedEdgeCharge; omega)
  · rename_i p hp₁ hp₂ q hq₁ hq₂
    have hr := bitRingStep_bounds E.clauseCount p.2 (!c.2) hk hp₂
    have h₁ := equal_visits p.1 q.1
    have h₂ := equal_visits p.1 c.1.1
    have h₃ := equal_visits p.2 c.1.2
    have h₄ := equal_visits q.2 (bitRingStep E.clauseCount (!c.2) p.2).value
    simp only [bitEdgeAllowed,allowedEdgeCharge]
    obtain ⟨hv,hl⟩ := hr
    omega
  · rename_i i hi j hj
    have hr := readBinaryIndex_cost cs i hi hU
    simp only [bitEdgeAllowed,allowedEdgeCharge]
    split
    · dsimp only; omega
    · rename_i row he
      have hh := bitClauseHas_cost c.1.1 c.2 row hc₁ (hcs row (readBinaryIndex_member _ _ _ he))
      have h₁ := equal_visits i j
      have h₂ := equal_visits i c.1.2
      dsimp only
      omega
  · rename_i i hi j hj
    have h := equal_visits i j
    simp only [bitEdgeAllowed,allowedEdgeCharge]
    omega

def trialEdgeCharge (U M K : ℕ) := 2*sideCharge U M+portCharge U M+allowedEdgeCharge (2*U) K+7

theorem bitTrial_cost (E : EdgeMetadata) (cs : List WordClause) (x y z : List Bool) {U : ℕ}
    (hU : 1 ≤ U) (hx : x.length ≤ U) (hy : y.length ≤ U) (hz : z.length ≤ U)
    (hr : E.ringSize.length ≤ U) (hp : E.ports.length ≤ U) (hk : E.clauseCount.length ≤ U)
    (hv : ∀ w ∈ E.varWords, w.length ≤ U)
    (hcs : ∀ c ∈ cs, c.1.1.length ≤ U ∧ c.2.1.1.length ≤ U ∧ c.2.2.1.length ≤ U) :
    (bitTrial E cs x y z).visits ≤ trialEdgeCharge U E.varWords.length cs.length := by
  have ha := bitSide_bounds E x hU hx hr hp hk hv
  have hb := bitSide_bounds E y hU hy hr hp hk hv
  have hc := bitToken_bounds E z hU hz hr hv
  have hn : U ≤ 2*U := by omega
  let A := allowedEdgeCharge (2*U) cs.length
  have hp' : 1 ≤ A := (show 1 ≤ 70 by decide).trans (Nat.le_add_left _ _)
  let t : Scan Bool := match (bitSide E x).value,(bitSide E y).value,(bitToken E z).value with
    | some a,some b,some c => bitEdgeAllowed E cs a b c
    | _,_,_ => ⟨false,1⟩
  have hT : t.visits ≤ A := by
    dsimp only [t]
    split
    · rename_i a b c h₁ h₂ h₃
      exact bitEdgeAllowed_cost E cs a b c (hU.trans hn) (hk.trans hn)
        (fun r hr => ⟨(hcs r hr).1.trans hn,(hcs r hr).2.1.trans hn,(hcs r hr).2.2.trans hn⟩)
        (ha.2 _ h₁) (hb.2 _ h₂) (hc.2 _ h₃)
    · exact hp'
  change (bitSide E x).visits+(bitSide E y).visits+(bitToken E z).visits+t.visits+4 ≤
    2*sideCharge U E.varWords.length+portCharge U E.varWords.length+A+7
  omega

end Grid.BudgetRun
