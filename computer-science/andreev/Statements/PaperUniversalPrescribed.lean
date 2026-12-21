import PaperUniversalCircuit
import CompactUniversal
import OpenMatrix
import CostCatalogue

namespace Andreev.Paper

open Andreev.Bit Andreev.Network Andreev.Projection Andreev.Unroll Andreev.Cost
open DG285.Membership.FieldInput DG285.Plane

/-- Turn the prefix data lists of a readable table into switch lists.
No restriction on the widths is needed to form this catalogue. -/
noncomputable def prefixTable {K : Type} [Field K] {k : ℕ} (v : Compact.Family)
    {B : ℕ} (fixed : fixedCompact v B) (s : CircuitSize)
    (w : ReadableTable K k (v.circuit s).accepted) :
    Catalogue K k s.val (Compact.familyCount s) B := by
  let slot := Fin.castAddEmb (n := Compact.familyCount s) s.val
  let address := slot.trans w.address
  refine {
    pred := fun σ x => (v.circuit s).accepted (Fin.append σ x)
    read := w.programmed
    address := fun _ _ => rfl
    labels := fun _ _ => rfl
    switch := address
    separate := ?_
    lists := fun j a => w.symbols (slot j) a
    disjoint := fun j => w.disjoint (slot j)
    control := ?_
    fixed := ?_
    small := fixed s
    realizes := ?_
  }
  · intro σ i j same
    have rank := congrArg Fin.val (w.address.injective same)
    change Compact.familyCount s + i.val = j.val at rank
    have := j.isLt
    omega
  · intro σ j y
    rw [w.programmed_matrix]
    constructor
    · exact fun h => h.2 j rfl
    · intro hy
      refine ⟨(w.partition (slot j) y).mpr ?_, ?_⟩
      · cases hj : σ j
        · exact Or.inl (hj ▸ hy)
        · exact Or.inr (hj ▸ hy)
      · intro l equal
        have jl : j = l := address.injective equal
        subst l
        exact hy
  · intro σ τ z hz
    funext y
    apply Bool.eq_iff_iff.mpr
    rw [w.programmed_matrix, w.programmed_matrix]
    constructor <;> intro h <;> exact ⟨h.1, fun j hj => (hz j hj.symm).elim⟩
  · intro n g c hg hn
    let i : ToProgram := ⟨s,n,g,c,hg⟩
    exact ⟨i.compactBits, v.realizes i⟩

abbrev CompactSetting (v : Compact.Family) :=
  (i : UniversalInput v.constant) × (Fin (Compact.familyCount i.size) → Bool)

noncomputable def compactSettingWord {v : Compact.Family} (z : CompactSetting v) :=
  wordPair z.1.word (List.ofFn z.2)

private def compactSwitchWord {v : Compact.Family} (z : CompactSetting v) : SwitchWord :=
  ⟨v.setup z.1,z.2⟩

private theorem compactOpenTime (v : Compact.Family) {w : Construction}
    (h : RepresentationTime id w) :
    OrderTime (fun z : CompactSetting v => Q z.1.f) compactSettingWord
      (fun z => SwitchWord.matrix w (compactSwitchWord z)) := by
  have input := WordTime.self (@compactSettingWord v)
  have changeWord : WordTime (@compactSettingWord v) (fun z => (compactSwitchWord z).word) :=
    (input.left.trans (v.setupTime.reindex Sigma.fst)).pair input.right
  refine (changeWord.trans (h.openMatrix.reindex compactSwitchWord)).orderTime 22 ?_
  intro z
  refine le_trans ?_ (compactSwitchWord z).word_length
  simp only [compactSettingWord, compactSwitchWord, SwitchWord.word, wordPair_length]
  exact Nat.add_le_add_right (v.shorter z.1) _

/-- The order bound applies to construction and both maps for the same
field presentation. The circuit-setting machine has a bound in the size budget. -/
def PrescribedMachines (v : Compact.Family) (w : Construction) : Prop :=
  Compact.UniversalOrder v w ∧
  OrderTime (fun z : CompactSetting v => Q z.1.f) compactSettingWord
    (fun z => SwitchWord.matrix w (compactSwitchWord z))

/-- The mathematical existence claim over the supplied finite field. -/
def PrescribedFields (v : Compact.Family) (B : ℕ) : Prop :=
  ∀ (s : CircuitSize) (K : Type) [Field K] [Fintype K] (k : ℕ),
    (v.constant : ℝ) * (s.val : ℝ) * Real.logb 2 s.val * Real.logb 2 (Fintype.card K) ≤
      min (k : ℝ) (Real.sqrt (Fintype.card K)) →
    k ≤ Fintype.card K / 3 →
    Nonempty (Catalogue K k s.val (Compact.familyCount s) B)

/-- A full interval from the Johnson cutoff for sufficiently large fields. -/
def PrescribedInterval (B : ℕ) : Prop :=
  ∃ A : ℕ, ∀ (s : CircuitSize) (K : Type) [Field K] [Fintype K] (k : ℕ),
    (A : ℝ) * (s.val : ℝ)^2 * (Real.logb 2 s.val)^5 ≤ (Fintype.card K : ℝ) →
    johnson (Fintype.card K) ≤ k → k ≤ Fintype.card K / 3 →
    Nonempty (Catalogue K k s.val (Compact.familyCount s) B)

/-- Theorem 4. The common machine, the zero-padded predicates, the local
readout, and the number of switches refer to one family of catalogues. -/
theorem theorem4 :
    ∃ (v : Compact.Family) (w : Construction) (B : ℕ),
      0 < v.constant ∧ PrescribedMachines v w ∧
      (∀ s : CircuitSize, Compact.familyCount s ≤ 209 * (s.val * (Nat.log 2 s.val + 1))) ∧
      realizesCompact v ∧ fixedCompact v B ∧
      (∀ i : UniversalInput v.constant,
        i.size.val ≤ Q i.f ∧
        ∃ t : Catalogue (AdjoinRoot i.f) i.k i.size.val (Compact.familyCount i.size) B,
          (∀ σ x, t.pred σ x ↔ (v.circuit i.size).accepted (Fin.append σ x)) ∧
          ∀ σ, (t.read σ).matrix = ((w (v.setup i).base).programmed σ).matrix ∧
            (t.read σ).address = ((w (v.setup i).base).programmed σ).address ∧
            (t.read σ).symbols = ((w (v.setup i).base).programmed σ).symbols) ∧
      PrescribedFields v B ∧ PrescribedInterval B := by
  obtain ⟨v⟩ := Compact.family
  obtain ⟨w, clock, _, _⟩ := prescribed_time
  obtain ⟨B,hB⟩ := Compact.linear
  have fixed : fixedCompact v B := v.fixed hB
  refine ⟨v, w, B, v.constant_pos, ⟨v.prescribedWith clock, compactOpenTime v clock⟩,
    Compact.familyCount_upper, v.realizes, fixed, ?_, ?_, ?_⟩
  · intro i
    exact ⟨(v.lower i.size).trans (v.setup i).base.size_le,
      prefixTable v fixed i.size (w (v.setup i).base), fun _ _ => Iff.rfl,
      fun _ => ⟨rfl,rfl,rfl⟩⟩
  · intro s K _ _ k room cap
    obtain ⟨W⟩ := v.overField s K k room cap
    exact ⟨prefixTable v fixed s W⟩
  · obtain ⟨A, interval⟩ := v.interval
    refine ⟨A, fun s K _ _ k order below above => ?_⟩
    obtain ⟨W⟩ := interval s K k order below above
    exact ⟨prefixTable v fixed s W⟩

#print axioms theorem4

end Andreev.Paper
