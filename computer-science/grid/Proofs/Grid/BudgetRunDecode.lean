import Grid.BudgetRunMetadata

/-! The three matching labels decode using the prepared binary words.
The bounded mixed-radix identities are used only for the specification. -/
namespace Grid.BudgetRun
open MatchCost Pipeline.Binary Complexity.CookTableau Complexity.ThreeSAT ThreeMatching Finset
variable {m k : ℕ}

abbrev BitPort := List Bool × List Bool
abbrev BitSide := BitPort ⊕ (List Bool ⊕ List Bool)
abbrev BitToken := BitPort × Bool

def eraseBitPort (a : BitPort) : ℕ × ℕ := (value a.1,value a.2)

def eraseBitSide : BitSide → (ℕ × ℕ) ⊕ (ℕ ⊕ ℕ)
  | .inl a => .inl (eraseBitPort a)
  | .inr (.inl a) => .inr (.inl (value a))
  | .inr (.inr a) => .inr (.inr (value a))

def eraseBitToken (a : BitToken) : (ℕ × ℕ) × Bool := (eraseBitPort a.1,a.2)

def erasePort (F : Formula m k) (p : Port F) : ℕ × ℕ := (p.1.val.val,p.2.val)

def eraseSide (F : Formula m k) : Side F → (ℕ × ℕ) ⊕ (ℕ ⊕ ℕ)
  | .inl p => .inl (erasePort F p)
  | .inr (.inl j) => .inr (.inl j.val)
  | .inr (.inr j) => .inr (.inr j.val)

def eraseToken (F : Formula m k) (p : ThreeMatching.Token F) : (ℕ × ℕ) × Bool :=
  (erasePort F p.1,p.2)

def bitPort (E : EdgeMetadata) (label : List Bool) : Scan (Option BitPort) :=
  let step := divide label E.ringSize
  let addr := readBinaryIndex E.varWords step.value.quotient
  ⟨addr.value.map (fun v => (v,step.value.remainder)),step.visits+addr.visits+2⟩

def bitSide (E : EdgeMetadata) (label : List Bool) : Scan (Option BitSide) :=
  let first := subtract false label E.ports
  if first.value.borrow then
    let port := bitPort E label
    ⟨port.value.map Sum.inl,first.visits+port.visits+2⟩
  else
    let second := subtract false first.value.word E.clauseCount
    let data := if second.value.borrow then .inl first.value.word else .inr second.value.word
    ⟨some (.inr data),first.visits+second.visits+3⟩

def bitToken (E : EdgeMetadata) (label : List Bool) : Scan (Option BitToken) :=
  let port := bitPort E label.tail
  ⟨port.value.map (fun p => (p,label.headD false)),port.visits+2⟩

theorem bitPort_value (E : EdgeMetadata) (F : Formula m k) (U : List (Fin m))
    (hU : U = (used F).sort (· ≤ ·)) (hV : E.varWords.map value = U.map Fin.val)
    (hR : value E.ringSize = k+1) (i : Fin (portCount F)) (b : List Bool) (hb : value b = i.val) :
    (bitPort E b).value.map eraseBitPort = some (erasePort F (unpackPort F U hU i)) := by
  let p : Fin (used F).card × Fin (k+1) := finProdFinEquiv.symm i
  have hp : p.1.val < U.length := by rw [hU,Finset.length_sort]; exact p.1.isLt
  have hdiv := divide_value b E.ringSize
  dsimp only at hdiv
  rw [hR,hb] at hdiv
  have hq : value (divide b E.ringSize).value.quotient = p.1.val := hdiv.1
  have hr : value (divide b E.ringSize).value.remainder = p.2.val := hdiv.2
  have hread : ((readBinaryIndex E.varWords (divide b E.ringSize).value.quotient).value.map value) =
      some (U.get ⟨p.1.val,hp⟩).val := by
    rw [readBinaryIndex_value,hq,← List.get?_map,hV,List.get?_map,List.get?_eq_get hp]
    rfl
  unfold bitPort
  dsimp only
  cases h : (readBinaryIndex E.varWords (divide b E.ringSize).value.quotient).value with
  | none => rw [h] at hread; cases hread
  | some w =>
    have hv : value w = (U.get ⟨p.1.val,hp⟩).val := by rw [h] at hread; exact Option.some.inj hread
    change some (value w,value (divide b E.ringSize).value.remainder) = _
    rw [hv,hr]
    rfl

theorem bitPort_equiv (E : EdgeMetadata) (F : Formula m k) (U : List (Fin m))
    (hU : U = (used F).sort (· ≤ ·)) (hV : E.varWords.map value = U.map Fin.val)
    (hR : value E.ringSize = k+1) (p : Port F) (b : List Bool)
    (hb : value b = (portEquiv F p).val) :
    (bitPort E b).value.map eraseBitPort = some (erasePort F p) := by
  rw [bitPort_value E F U hU hV hR _ _ hb,unpackPort_eq,Equiv.symm_apply_apply]

private theorem noBorrow {x y : List Bool} (h : value y ≤ value x) :
    (subtract false x y).value.borrow = false :=
  Bool.eq_false_iff.mpr (fun he => not_lt_of_ge h ((subtract_borrow x y).mp he))

theorem bitSide_equiv (E : EdgeMetadata) (F : Formula m k) (U : List (Fin m))
    (hU : U = (used F).sort (· ≤ ·)) (hV : E.varWords.map value = U.map Fin.val)
    (hR : value E.ringSize = k+1) (hP : value E.ports = portCount F)
    (hK : value E.clauseCount = k) (p : Side F) (b : List Bool)
    (hb : value b = (sideEquiv F p).val) :
    (bitSide E b).value.map eraseBitSide = some (eraseSide F p) := by
  rcases p with p | j | j
  · have hb' : value b = (portEquiv F p).val := hb
    have hlt : value b < value E.ports := by rw [hb',hP]; exact (portEquiv F p).isLt
    have h := (subtract_borrow b E.ports).mpr hlt
    have hz := bitPort_equiv E F U hU hV hR p b hb'
    simp only [bitSide,h,if_true,Option.map_map,Function.comp_def,eraseSide,eraseBitSide]
    cases he : (bitPort E b).value <;> simp_all
  · have hb' : value b = portCount F+j.val := hb
    have hle : value E.ports ≤ value b := by rw [hP,hb']; exact Nat.le_add_right _ _
    have hrest := subtract_ordinary b E.ports hle
    rw [hb',hP,Nat.add_sub_cancel_left] at hrest
    have hlt : value (subtract false b E.ports).value.word < value E.clauseCount := by rw [hrest,hK]; exact j.isLt
    simp only [bitSide,noBorrow hle,Bool.false_eq_true,if_false,(subtract_borrow ..).mpr hlt,if_true,
      Option.map_some,eraseBitSide,eraseSide,hrest]
    change some (Sum.inr (Sum.inl (value (subtract false b E.ports).value.word))) = _
    rw [hrest]
  · have hb' : value b = portCount F+(k+j.val) := hb
    have hle : value E.ports ≤ value b := by rw [hP,hb']; exact Nat.le_add_right _ _
    have hrest := subtract_ordinary b E.ports hle
    rw [hb',hP,Nat.add_sub_cancel_left] at hrest
    have hle' : value E.clauseCount ≤ value (subtract false b E.ports).value.word := by
      rw [hrest,hK]; exact Nat.le_add_right _ _
    have hlast := subtract_ordinary (subtract false b E.ports).value.word E.clauseCount hle'
    rw [hrest,hK,Nat.add_sub_cancel_left] at hlast
    simp only [bitSide,noBorrow hle,noBorrow hle',Bool.false_eq_true,if_false,
      Option.map_some,eraseBitSide,eraseSide,hlast]
    change some (Sum.inr (Sum.inr (value (subtract false (subtract false b E.ports).value.word E.clauseCount).value.word))) = _
    rw [hlast]

theorem bitToken_equiv (E : EdgeMetadata) (F : Formula m k) (U : List (Fin m))
    (hU : U = (used F).sort (· ≤ ·)) (hV : E.varWords.map value = U.map Fin.val)
    (hR : value E.ringSize = k+1) (p : ThreeMatching.Token F) (b : List Bool)
    (hb : value b = (tokenEquiv F p).val) :
    (bitToken E b).value.map eraseBitToken = some (eraseToken F p) := by
  obtain ⟨p,s⟩ := p
  have hb' : value b = s.toNat+2*(portEquiv F p).val := by
    cases s <;> exact hb
  have ht : value b.tail = (portEquiv F p).val := by
    rw [tail_value,hb']
    cases s <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> omega
  have hs : b.headD false = s := by
    rw [head_value,hb']
    cases s <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> simp
  have hz := bitPort_equiv E F U hU hV hR p b.tail ht
  simp only [bitToken,Option.map_map,Function.comp_def,eraseBitToken,eraseToken,hs]
  cases he : (bitPort E b.tail).value <;> simp_all

end Grid.BudgetRun
