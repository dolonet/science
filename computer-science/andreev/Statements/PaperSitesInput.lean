import PacketInput
import TwoReadingsTime
import CubicOrder

namespace Andreev.Bit.PaperSites

open Andreev.Two

/-- Field elements in a specified order, with the subfield embedding. -/
structure Fields where
  F : Type
  K : Type
  [base : Field F]
  [ext : Field K]
  [alg : Algebra F K]
  [fintypeF : Fintype F]
  [fintypeK : Fintype K]
  [decF : DecidableEq F]
  [decK : DecidableEq K]
  f : Numbering F
  k : Numbering K

attribute [instance] Fields.base Fields.ext Fields.alg Fields.fintypeF
  Fields.fintypeK Fields.decF Fields.decK

def Fields.word (i : Fields) :=
  wordPair (packetField i.f)
    (wordPair (packetField i.k) (packetArray i.f i.k (algebraMap i.F i.K)))

theorem Fields.input {I : Type*} {A : Type} [Fintype A] {x : I → List A}
    (i : I → Fields) (h : WordTime x (fun t => (i t).word)) :
    FieldTime x (fun t => (i t).f) ∧ FieldTime x (fun t => (i t).k) ∧
      MapTime x (fun t => (i t).f) (fun t => (i t).k)
        (fun t => algebraMap (i t).F (i t).K) :=
  ⟨⟨h.left.left, h.left.right.left, h.left.right.right⟩,
    ⟨h.right.left.left, h.right.left.right.left, h.right.left.right.right⟩,
    h.right.right⟩

theorem Fields.base_le (i : Fields) : i.f.size ≤ i.k.size := by
  simp only [Numbering.size_card]
  exact Fintype.card_le_of_injective (algebraMap i.F i.K) (algebraMap i.F i.K).injective

theorem Fields.one_le (i : Fields) : 1 ≤ i.k.size := by
  rw [Numbering.size_card]
  exact Fintype.card_pos

theorem Fields.square_le_cube (i : Fields) : i.k.size * i.k.size ≤ i.k.size ^ 3 := by
  rw [pow_succ, pow_two]
  exact Nat.le_mul_of_pos_right _ i.one_le

theorem Fields.le_cube (i : Fields) : i.k.size ≤ i.k.size ^ 3 :=
  (Nat.le_mul_of_pos_right _ i.one_le).trans i.square_le_cube

theorem Fields.length (i : Fields) : i.word.length ≤ 7 * i.k.size ^ 3 := by
  simp only [word, wordPair_length, PacketRequest.field_length, packetArray, numericTable_length]
  calc
    _ ≤ (i.k.size + (i.k.size ^ 3 + i.k.size ^ 3)) +
        ((i.k.size + (i.k.size ^ 3 + i.k.size ^ 3)) + i.k.size * i.k.size) := by
      have := i.base_le
      gcongr
    _ ≤ 7 * i.k.size ^ 3 := by
      have := i.le_cube
      have := i.square_le_cube
      omega

/-- The three stored reflection coefficients are the first three entries of
any nonsingular matrix inducing a nonidentity projective involution. -/
def reflectionOfMatrix {F : Type} [Field F] (a b c d : F) (det : a * d - b * c ≠ 0)
    (inv : Function.Involutive (matrixAct a b c d)) (nontrivial : matrixAct a b c d ≠ id) :
    Reflection F := by
  have trace := (matrixAct_reflection a b c d det inv nontrivial).1
  refine ⟨a, b, c, ?_, ?_⟩
  · intro singular
    apply det
    rw [trace]
    linear_combination -singular
  · by_contra! h
    obtain ⟨hb, hc, ha⟩ := h
    have ne : a ≠ 0 := by
      intro z
      exact det (by simp [hb, z])
    apply nontrivial
    rw [trace, ← ha, hb, hc]
    funext x
    cases x with
    | none => simp [matrixAct_none]
    | some x => simp [matrixAct_some, ne, mul_comm a x, mul_div_cancel_right₀]

theorem reflectionOfMatrix_act {F : Type} [Field F] (a b c d : F) (det : a * d - b * c ≠ 0)
    (inv : Function.Involutive (matrixAct a b c d)) (nontrivial : matrixAct a b c d ≠ id) :
    (reflectionOfMatrix a b c d det inv nontrivial).act = matrixAct a b c d := by
  classical
  have trace := (matrixAct_reflection a b c d det inv nontrivial).1
  subst d
  funext x
  cases x with
  | none =>
    rw [matrixAct_none]
    change (if c * 1 - a * 0 = 0 then none
      else some ((a * 1 + b * 0) / (c * 1 - a * 0))) = _
    simp
  | some x =>
    rw [matrixAct_some]
    change (if c * x - a * 1 = 0 then none
      else some ((a * x + b * 1) / (c * x - a * 1))) = _
    simp [sub_eq_add_neg]

/-- The projective-site input of the two-readings lemma. The room inequality below
allows arbitrarily many reflections if there are no sites. -/
structure Request where
  fld : Fields
  X : Type
  J : Type
  D : Type
  R : Type
  [fx : Fintype X]
  [fj : Fintype J]
  [decX : DecidableEq X]
  e : Numbering X
  j : Numbering J
  u : X ↪ Option fld.F
  rho : J → Reflection fld.F
  weight : X → J → fld.F
  part : D ⊕ R ≃ X
  square : Fintype.card fld.K = Fintype.card fld.F ^ 2
  room : 4 * lengthBound (Fintype.card J) (Fintype.card X) ≤ Fintype.card fld.F
  zeroData : ∀ a d, neighbors u rho weight a (part (.inl d)) = 0

attribute [instance] Request.fx Request.fj Request.decX

namespace Request

variable (i : Request)

def ell := lengthBound (Fintype.card i.J) (Fintype.card i.X)

/-- Reflections have no observable effect when the site set is empty. -/
def activeCount := if i.e.size = 0 then 0 else i.j.size

theorem activeCount_le : i.activeCount ≤ i.j.size := by
  unfold activeCount
  split <;> omega

def active (a : Fin i.activeCount) : i.J :=
  i.j.elem ⟨a.val, a.isLt.trans_le i.activeCount_le⟩

def activeNumber := Numbering.fin i.activeCount

def activeReflection (a : Fin i.activeCount) := i.rho (i.active a)

def activeWeight (x : i.X) (a : Fin i.activeCount) := i.weight x (i.active a)

theorem activeLength : lengthBound (Fintype.card (Fin i.activeCount)) (Fintype.card i.X) =
    i.ell := by
  by_cases h : i.e.size = 0
  · have hx : Fintype.card i.X = 0 := i.e.size_card.symm.trans h
    simp [ell, lengthBound, hx]
  · simp [ell, activeCount, h, i.j.size_card]

theorem activeNeighbors :
    neighbors i.u i.activeReflection i.activeWeight = neighbors i.u i.rho i.weight := by
  apply LinearMap.ext
  intro a
  funext x
  have hx : i.e.size ≠ 0 := by
    have := (i.e.rank x).isLt
    omega
  have hj : i.activeCount = i.j.size := if_neg hx
  let eq : Fin i.activeCount ≃ i.J := (finCongr hj).trans i.j.elem
  rw [neighbors_apply, neighbors_apply]
  exact Fintype.sum_equiv eq _ _ (fun j => rfl)

theorem noSites (h : i.e.size = 0) : i.activeCount = 0 ∧ i.ell = 0 ∧ IsEmpty i.D := by
  refine ⟨if_pos h, ?_, ⟨fun d => ?_⟩⟩
  · have empty := i.e.size_card.symm.trans h
    simp [ell, lengthBound, empty]
  · have impossible := (i.e.rank (i.part (.inl d))).isLt
    omega

def geometryWord :=
  wordPair i.fld.word <| wordPair (marks i.e.size) <| wordPair (marks i.activeCount) <|
  wordPair (packetArray i.e i.fld.f.option i.u) <|
  wordPair (packetArray i.activeNumber i.fld.f (fun a => (i.activeReflection a).a)) <|
  wordPair (packetArray i.activeNumber i.fld.f (fun a => (i.activeReflection a).b))
    (packetArray i.activeNumber i.fld.f (fun a => (i.activeReflection a).c))

def word :=
  wordPair i.geometryWord
    (packetArray (i.e.prod i.activeNumber) i.fld.f (fun p => i.activeWeight p.1 p.2))

theorem input :
    (FieldTime geometryWord (fun i => i.fld.f) ∧ FieldTime geometryWord (fun i => i.fld.k) ∧
      MapTime geometryWord (fun i => i.fld.f) (fun i => i.fld.k)
        (fun i => algebraMap i.fld.F i.fld.K)) ∧
    SizeTime geometryWord e ∧ SizeTime geometryWord activeNumber ∧
    MapTime geometryWord e (fun i => i.fld.f.option) (fun i x => i.u x) ∧
    ReflectionList geometryWord activeNumber (fun i => i.fld.f) activeReflection := by
  have all := WordTime.self geometryWord
  have head := all.left
  have site := all.right
  have maps := site.right
  have arrays := maps.right
  have coeff := arrays.right
  exact ⟨Fields.input fld head, site.left, maps.left, arrays.left,
    ⟨coeff.left, coeff.right.left, coeff.right.right⟩⟩

theorem weightInput :
    MatrixTime word e activeNumber (fun i => i.fld.f) activeWeight :=
  (WordTime.self word).right

theorem bounds : i.e.size ≤ i.fld.f.size ∧ i.activeCount ≤ i.fld.f.size := by
  have room := i.room
  rw [← i.e.size_card, ← i.j.size_card, ← i.fld.f.size_card, lengthBound,
    Nat.add_mul, Nat.mul_assoc] at room
  have nonneg := Nat.zero_le (i.j.size * i.e.size)
  have n : i.e.size ≤ i.fld.f.size := by omega
  refine ⟨n, ?_⟩
  by_cases h : i.e.size = 0
  · simp [activeCount, h]
  · rw [activeCount, if_neg h]
    have big := Nat.le_mul_of_pos_right i.j.size (Nat.pos_of_ne_zero h)
    omega

theorem length : i.word.length ≤ 15 * i.fld.k.size ^ 3 := by
  have fn := i.fld.base_le
  have hs := i.bounds.1.trans fn
  have hj := i.bounds.2.trans fn
  have hf := i.fld.length
  have sq := i.fld.square_le_cube
  have lin := i.fld.le_cube
  have optionSize : i.fld.f.option.size = i.fld.f.size + 1 := by
    change 1 + i.fld.f.size = i.fld.f.size + 1
    omega
  simp only [word, geometryWord, wordPair_length, marks_length, packetArray, numericTable_length,
    Numbering.prod, activeNumber, Numbering.fin, optionSize]
  have opt : i.e.size * (i.fld.f.size + 1) ≤ 2 * i.fld.k.size ^ 3 := by
    rw [Nat.mul_add, Nat.mul_one]
    have prod := Nat.mul_le_mul hs fn
    omega
  have map : i.activeCount * i.fld.f.size ≤ i.fld.k.size ^ 3 :=
    (Nat.mul_le_mul hj fn).trans sq
  have weights : i.e.size * i.activeCount * i.fld.f.size ≤ i.fld.k.size ^ 3 := by
    rw [show i.fld.k.size ^ 3 = i.fld.k.size * i.fld.k.size * i.fld.k.size by ring]
    exact Nat.mul_le_mul (Nat.mul_le_mul hs hj) fn
  omega

end Request

#print axioms Fields.input
#print axioms reflectionOfMatrix_act
#print axioms Request.activeNeighbors
#print axioms Request.length
#print axioms Request.input

end Andreev.Bit.PaperSites
