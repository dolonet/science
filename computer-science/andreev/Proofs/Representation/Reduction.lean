import Data

/-! A representation and projection derived from the circuit and field data.
The interface assumes a supplied tower, not a basis, table, or decoding lemma.
All grid addresses are retained. The bound on spare rows is correspondingly
stronger than the optimized bound in Appendix D. -/
namespace DG285.Plane
open Grid Andreev Andreev.Projection
open scoped BigOperators Classical
noncomputable section

variable {F K : Type} [Field F] [Fintype F] [Field K] [Fintype K]
    {s n k : ℕ} (t : Tower F K) (c : Grid.Circuit n s)

def recordEquiv : Grid.Record ≃ Bool × Bool × Bool where
  toFun r := (r.left,r.right,r.result)
  invFun r := ⟨r.1,r.2.1,r.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem size_ge_two (a : Grid.Circuit n s) : 2 ≤ s := by
  have neq : a.outputColumn.val ≠ a.output.val := fun e => a.outputColumn_ne (Fin.ext e)
  omega

def chooseScheme (big : 8*(s-1) < Fintype.card F) (hs : 2 ≤ s) : Scheme F s := by
  have ha : Nonempty (Fin s ↪ F) := Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_fin]; omega)
  have hb : Nonempty (Bool ↪ F) := Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_bool]; omega)
  have he : Nonempty ((Bool × Bool × Bool) ↪ F) := Function.Embedding.nonempty_of_card_le
    (by simp; omega)
  exact ⟨Classical.choice ha,Classical.choice ha,Classical.choice hb,
    recordEquiv.toEmbedding.trans (Classical.choice he)⟩

/-- All rows on L and enough fresh addresses for the extra zeros. -/
def Room (F K : Type) [Fintype F] [Fintype K] (s k : ℕ) : Prop :=
  8*(s-1) < Fintype.card F ∧ D F s ≤ k ∧
  k - D F s ≤ Fintype.card K - Fintype.card F * Fintype.card F

/-- A table and a local readout with the exact predicate of the given circuit. -/
structure Result (K : Type) [Field K] (c : Grid.Circuit n s) (k : ℕ) where
  rep : Representation K K (BoundedPolynomial K k) (Fin n) Bool
  onPoly : ∀ p x, rep.value p x = p.val.eval x
  onBits : rep.accepts = accepted c
  singleton : Symbols rep

/-- Explicitly pass t as an argument even though the result forgets the tower. -/
def reduction (t : Tower F K) (c : Grid.Circuit n s) (h : Room F K s k) :
    Result K c k := by
  let z := chooseScheme h.1 (size_ge_two c)
  have hs : 0 < s := lt_of_lt_of_le Nat.zero_lt_two (size_ge_two c)
  have hr : k - D F s ≤ Fintype.card K - (rows t).card := by
    rw [rows_card]
    exact h.2.2
  let Z := Classical.choose (exists_padding (rows t) (lists t z c) h.2.1 hr)
  have hsZ := Classical.choose_spec (exists_padding (rows t) (lists t z c) h.2.1 hr)
  have hd : Disjoint (rows t) Z := hsZ.1
  have hz : Z.card + D F s = k := hsZ.2.1 ▸ Nat.sub_add_cancel h.2.1
  let R : Result K c (Z.card + D F s) :=
    ⟨Bridge.assemble (raw t z c hs h.1) Z hd (solutions c) (solutions_read c),
      fun _ _ => rfl, rfl, padded_symbols t z c hs h.1 Z hd⟩
  exact hz ▸ R

/-- Fitting is tested against polynomial evaluations, not a supplied word map. -/
def Fitting (a : Result K c k) :=
  {p : BoundedPolynomial K k // ∀ x, a.rep.marked x (p.val.eval x)}

def exactEquiv (a : Result K c k) : Fitting c a ≃ {x // accepted c x} := by
  let e : Fitting c a ≃ {p // a.rep.toTable.Contains p} :=
    Equiv.subtypeEquiv (Equiv.refl _) (by
      intro p
      change (∀ x, a.rep.marked x (p.val.eval x)) ↔ ∀ x, a.rep.marked x (a.rep.value p x)
      simp only [a.onPoly])
  exact e.trans (a.rep.equiv.trans (Equiv.subtypeEquiv (Equiv.refl _) (by
    intro x; simp [a.onBits])))

theorem existence_iff (t : Tower F K) (h : Room F K s k) :
    (∃ p : BoundedPolynomial K k, ∀ x,
      (reduction t c h).rep.marked x (p.val.eval x)) ↔ ∃ x, accepted c x := by
  simpa only [Fitting,nonempty_subtype] using
    (exactEquiv c (reduction t c h)).nonempty_congr

attribute [local instance] boundedPolynomialFintype

theorem solution_count (t : Tower F K) (h : Room F K s k) :
    Fintype.card {p : BoundedPolynomial K k // ∀ x,
      (reduction t c h).rep.marked x (p.val.eval x)} =
      Fintype.card {x // accepted c x} :=
  Fintype.card_congr (exactEquiv c (reduction t c h))

/-- Equation (2), starting at the circuit. -/
theorem projection (t : Tower F K) (h : Room F K s k)
    {R S : Type*} [CommSemiring R] [CommSemiring S] (φ : R →+* S) :
    MvPolynomial.eval₂Hom (MvPolynomial.C.comp φ)
      (fun cell => (reduction t c h).rep.cellWeight
        (fun i b => MvPolynomial.X (i,b)) cell.1 cell.2)
      (nisanWigderson K R k) =
    ∑ x : {x // accepted c x}, ∏ i,
      (MvPolynomial.X (i,x.val i) : MvPolynomial (Fin n × Bool) S) := by
  let a := reduction t c h
  have hh := nisanWigderson_projection a.rep a.onPoly φ
  rw [a.onBits] at hh
  exact hh

#print axioms reduction
#print axioms exactEquiv
#print axioms existence_iff
#print axioms solution_count
#print axioms projection
end
end DG285.Plane
