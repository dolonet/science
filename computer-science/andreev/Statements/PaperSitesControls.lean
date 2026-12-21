import PaperSitesReadings
import PaperSitesBasis
import IndependentTime

namespace Andreev.Bit.PaperSites

open Andreev.Two DG29.TraceControls

/-- The local rows of the independent-controls lemma, with an explicit basis and
selected bit positions. Any local system satisfying the transfer condition is
allowed, including one with additional sites counted among auxiliary rows. -/
structure ControlRequest where
  fld : Fields
  [charK : CharP fld.K 2]
  [bitF : Algebra Bit fld.F]
  [bitK : Algebra Bit fld.K]
  [tower : IsScalarTower Bit fld.F fld.K]
  X : Type
  Y : Type
  D : Type
  R : Type
  B : Type
  [fx : Fintype X]
  [fy : Fintype Y]
  [fd : Fintype D]
  [fb : Fintype B]
  e : Numbering X
  z : Numbering Y
  d : Numbering D
  b : Numbering B
  T : Finset fld.K
  S : RowSystem fld.F fld.K X Y D R T
  ell : ℕ
  m : ℕ
  coords : fld.F ≃ₗ[Bit] (Fin m → Bit)
  pi : B ↪ R × Fin m
  card : T.card = 2 * ell
  room : 2 * T.card ≤ 2 ^ m
  cardF : Fintype.card fld.F = 2 ^ m
  cardK : Fintype.card fld.K = 2 ^ (2 * m)
  M : (X → fld.F) →ₗ[fld.F] (X → fld.F)
  zeroData : ∀ a d, M a (S.site (.inl d)) = 0
  transfer : S.TransferProperty ell M

attribute [instance] ControlRequest.charK ControlRequest.bitF ControlRequest.bitK
  ControlRequest.tower ControlRequest.fx ControlRequest.fy ControlRequest.fd ControlRequest.fb

namespace ControlRequest

variable (i : ControlRequest)

def dataSite (d : i.D) := i.S.site (.inl d)

def bitSite (b : i.B) : i.X × Fin i.m :=
  (i.S.site (.inr (i.pi b).1), (i.pi b).2)

/-- The input contains the basis vectors, not their inverse coordinate table.
The selected bits are given as pairs of site and basis indices. -/
noncomputable def word :=
  wordPair i.fld.word <| wordPair (rowWord i.e i.z i.fld.f i.fld.k i.S) <|
  wordPair (marks i.ell) <| wordPair (marks i.m) <|
  wordPair (packetArray (Numbering.fin i.m) i.fld.f (basisVector i.coords)) <|
  wordPair (marks i.d.size) <| wordPair (packetArray i.d i.e i.dataSite) <|
  wordPair (marks i.b.size)
    (packetArray i.b (i.e.prod (Numbering.fin i.m)) i.bitSite)

theorem sizes :
    i.e.size ≤ i.fld.k.size ∧ i.z.size ≤ i.fld.k.size ∧ i.d.size ≤ i.e.size ∧
    i.ell ≤ i.fld.k.size ∧ i.m ≤ i.fld.k.size ∧ i.b.size ≤ i.e.size * i.m := by
  let addr : i.X ⊕ i.Y ↪ i.fld.K := i.S.address.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩
  have xLe := Fintype.card_le_of_injective (fun a : i.X => addr (.inl a))
    (addr.injective.comp Sum.inl_injective)
  have yLe := Fintype.card_le_of_injective (fun a : i.Y => addr (.inr a))
    (addr.injective.comp Sum.inr_injective)
  have dLe := Fintype.card_le_of_injective i.dataSite
    (i.S.site.injective.comp Sum.inl_injective)
  have injective : Function.Injective i.bitSite := by
    intro a b same
    apply i.pi.injective
    have site := congrArg Prod.fst same
    have digit := congrArg Prod.snd same
    change i.S.site (.inr (i.pi a).1) = i.S.site (.inr (i.pi b).1) at site
    exact Prod.ext (Sum.inr_injective (i.S.site.injective site)) digit
  have bLe := Fintype.card_le_of_injective i.bitSite injective
  simp only [Fintype.card_prod, Fintype.card_fin] at bLe
  have mLe : i.m ≤ i.fld.f.size := by
    rw [i.fld.f.size_card, i.cardF]
    exact (Nat.lt_two_pow i.m).le
  have tLe := Finset.card_le_univ i.T
  rw [i.card] at tLe
  simp only [Numbering.size_card] at mLe ⊢
  exact ⟨xLe, yLe, dLe, by omega, mLe.trans (by
    simpa only [Numbering.size_card] using i.fld.base_le), bLe⟩

theorem length : i.word.length ≤ 21 * i.fld.k.size ^ 4 := by
  obtain ⟨hx, hy, hd, hl, hm, hb⟩ := i.sizes
  let q := i.fld.k.size
  change i.e.size ≤ q at hx
  change i.z.size ≤ q at hy
  change i.ell ≤ q at hl
  change i.m ≤ q at hm
  have fq : i.fld.f.size ≤ q := i.fld.base_le
  have dq := hd.trans hx
  have bq := hb.trans (Nat.mul_le_mul hx hm)
  have p := i.fld.one_le
  change 1 ≤ q at p
  have sq : q * q ≤ q ^ 3 := i.fld.square_le_cube
  have lin : q ≤ q ^ 3 := i.fld.le_cube
  have cube : q ^ 3 ≤ q ^ 4 := by
    rw [show (4 : ℕ) = 3 + 1 by decide, pow_succ]
    exact Nat.le_mul_of_pos_right _ p
  have scale : 7 * q ^ 3 ≤ 7 * q ^ 4 := Nat.mul_le_mul_left _ cube
  have fields : i.fld.word.length ≤ 7 * q ^ 4 := i.fld.length.trans scale
  have addr : (i.e.size + i.z.size) * q ≤ 2 * q ^ 4 := by
    rw [Nat.add_mul]
    have a := (Nat.mul_le_mul_right q hx).trans (sq.trans cube)
    have b := (Nat.mul_le_mul_right q hy).trans (sq.trans cube)
    omega
  have readings : (i.e.size * q) * (i.fld.f.size * i.fld.f.size) ≤ q ^ 4 := by
    rw [show q ^ 4 = (q * q) * (q * q) by ring]
    exact Nat.mul_le_mul (Nat.mul_le_mul_right q hx) (Nat.mul_le_mul fq fq)
  have aux : i.z.size * q * i.fld.f.size ≤ q ^ 4 := by
    apply le_trans _ cube
    rw [show q ^ 3 = (q * q) * q by ring]
    exact Nat.mul_le_mul (Nat.mul_le_mul_right q hy) fq
  have vectors : i.m * i.fld.f.size ≤ q ^ 4 :=
    (Nat.mul_le_mul hm fq).trans (sq.trans cube)
  have data : i.d.size * i.e.size ≤ q ^ 4 :=
    (Nat.mul_le_mul dq hx).trans (sq.trans cube)
  have pi : i.b.size * (i.e.size * i.m) ≤ q ^ 4 := by
    rw [show q ^ 4 = (q * q) * (q * q) by ring]
    exact Nat.mul_le_mul bq (Nat.mul_le_mul hx hm)
  have lin' := lin.trans cube
  have sq' := sq.trans cube
  simp only [word, rowWord, wordPair_length, marks_length, packetArray, numericTable_length,
    Numbering.prod, Numbering.sum, Numbering.fin]
  dsimp only [q] at *
  omega

abbrev Answer := ControlData i.S i.ell i.cardK i.M i.coords i.pi

/-- Membership masks in successively restricted numberings, the shift matrix,
and the table of trace checks on all extension symbols at the selected addresses.
The switches and the shift's columns share the same order. -/
noncomputable def answerWord (c : i.Answer) :=
  wordPair (List.ofFn (fun j => truthBit (i.fld.k.elem j ∉ i.T))) <|
  wordPair (List.ofFn (fun j => truthBit ((outsideNumber i.fld.k i.T).elem j ∈ c.checks))) <|
  wordPair (List.ofFn (fun j => truthBit ((checkNumber i.fld.k c.checks).elem j ∈ c.switches))) <|
  wordPair (packetArray (i.b.prod (switchNumber i.fld.k c.switches)) bitField
    (fun p => c.shift (Pi.basisFun Bit c.switches p.2) p.1))
    (packetArray ((checkNumber i.fld.k c.checks).prod i.fld.k) bitField
      (fun p => symbolCheck i.cardK i.T p.1.val.val p.2))

/-- The explicit local rows and the selected positions determine a timed
construction of the external checks and the invertible program shift. -/
theorem independent :
    ∃ c : ∀ i : ControlRequest, i.Answer,
      OrderTime (fun i => i.fld.k.size) word (fun i => i.answerWord (c i)) := by
  have all := WordTime.self word
  obtain ⟨base, ext, _⟩ := Fields.input fld all.left
  have data := all.right
  have rows := rowsDecode data.left
  have params := data.right
  have ell := params.left
  have m := params.right.left
  have basis := params.right.right.left
  have d := params.right.right.right
  have positions := d.right.right
  have coords := basisCoordinates base cardF m bitField basis
  obtain ⟨c, clock⟩ := RowTime.independent rows base.size ext ell m d.left positions.left
    bitField coords d.right.left positions.right card room cardF cardK M zeroData transfer
  have outSize := clock.outside.sizeSubtype ext.size
  have checkSize := clock.checks.sizeSubtype outSize
  have tests : MatrixTime word (fun i => checkNumber i.fld.k (c i).checks)
      (fun i => i.fld.k) (fun _ => bitField)
      (fun i r v => symbolCheck i.cardK i.T r.val.val v) := by
    refine MatrixTime.build _ checkSize ext.size (WordTime.fixed word _) ?_
    intro J A _ y s r v env hr hv
    have field := ext.pull s env
    have outside := (clock.checks.pull s env).subtypeVal (outSize.pull s env) hr
    have address := (clock.outside.pull s env).subtypeVal field.size outside
    exact field.symbolCheck (fun j => (s j).cardK) (env.trans (m.reindex s)) bitField
      ((rows.addressSet ext.size).pull s env) address hv
  have output : WordTime word (fun i => i.answerWord (c i)) :=
    clock.outside.pair (clock.checks.pair (clock.switches.pair (clock.shift.pair tests)))
  exact ⟨c, output.orderPower 21 4 length⟩

end ControlRequest

#print axioms ControlRequest.length
#print axioms ControlRequest.independent

end Andreev.Bit.PaperSites
