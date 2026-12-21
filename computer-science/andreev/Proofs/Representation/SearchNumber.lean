import Numbering

namespace Andreev.Bit

variable {U : Type}

private theorem Numbering.existsRank (e : Numbering U) (p : U → Prop)
    (h : ∃ v, p v) : ∃ n : ℕ, ∃ v, p v ∧ (e.rank v).val = n := by
  obtain ⟨v, hv⟩ := h
  exact ⟨(e.rank v).val, v, hv, rfl⟩

/-- The witness of a predicate with least rank in the numbering. -/
noncomputable def Numbering.first (e : Numbering U) (p : U → Prop)
    (h : ∃ v, p v) : U := by
  classical
  exact Classical.choose (Nat.find_spec (e.existsRank p h))

theorem Numbering.first_spec (e : Numbering U) (p : U → Prop)
    (h : ∃ v, p v) : p (e.first p h) := by
  classical
  exact (Classical.choose_spec (Nat.find_spec (e.existsRank p h))).1

theorem Numbering.first_min (e : Numbering U) (p : U → Prop)
    (h : ∃ v, p v) {v : U} (hv : p v) : e.rank (e.first p h) ≤ e.rank v := by
  classical
  change (e.rank (e.first p h)).val ≤ (e.rank v).val
  have hr : (e.rank (e.first p h)).val = Nat.find (e.existsRank p h) :=
    (Classical.choose_spec (Nat.find_spec (e.existsRank p h))).2
  rw [hr]
  exact Nat.find_min' (e.existsRank p h) ⟨v, hv, rfl⟩

variable {I : Type*} {A : Type} [Fintype A] {V : I → Type}
  {x : I → List A} {e : ∀ i, Numbering (V i)} {p : ∀ i, V i → Prop}

private theorem TestTime.atIndex (test : TestTime x e p) :
    WordTime
      (fun k : (i : I) × Fin (e i).size => wordPair (x k.1) (marks k.2.val))
      (fun k => [truthBit (p k.1 ((e k.1).elem k.2))]) := by
  let old := fun k : (i : I) × Fin (e i).size => x k.1
  let pos := fun k : (i : I) × Fin (e i).size => marks k.2.val
  have table : WordTime x (fun i => List.ofFn (fun j => truthBit (p i ((e i).elem j)))) :=
    test
  exact WordTime.ofFn
    (fun k j => truthBit (p k.1 ((e k.1).elem j))) (fun k => k.2)
    ((WordTime.fst old pos).trans (table.reindex (fun k : (i : I) × Fin (e i).size => k.1)))
    (WordTime.snd old pos)

/-- Decide the existential quantifier over the numbered type. -/
theorem TestTime.any (test : TestTime x e p) (count : SizeTime x e) :
    WordTime x (fun i => [truthBit (∃ v, p i v)]) := by
  refine (WordTime.anyFin (fun i j => truthBit (p i ((e i).elem j))) count
    test.atIndex).congr (fun _ => rfl) ?_
  intro i
  congr 1
  rw [Bool.eq_iff_iff, List.any_eq_true, truthBit_iff]
  constructor
  · rintro ⟨j, _, hj⟩
    exact ⟨(e i).elem j, (truthBit_iff _).mp hj⟩
  · rintro ⟨v, hv⟩
    refine ⟨(e i).rank v, List.mem_finRange _, (truthBit_iff _).mpr ?_⟩
    simpa [Numbering.rank] using hv

/-- Decide the universal quantifier over the numbered type. -/
theorem TestTime.all (test : TestTime x e p) (count : SizeTime x e) :
    WordTime x (fun i => [truthBit (∀ v, p i v)]) := by
  refine (WordTime.allFin (fun i j => truthBit (p i ((e i).elem j))) count
    test.atIndex).congr (fun _ => rfl) ?_
  intro i
  congr 1
  rw [Bool.eq_iff_iff, List.all_eq_true, truthBit_iff]
  constructor
  · intro hall v
    have hv := (truthBit_iff _).mp (hall ((e i).rank v) (List.mem_finRange _))
    simpa [Numbering.rank] using hv
  · intro hall j _
    exact (truthBit_iff _).mpr (hall _)

/-- Write the rank of the least witness in the numbering. -/
theorem TestTime.first (test : TestTime x e p) (count : SizeTime x e)
    (h : ∀ i, ∃ v, p i v) :
    ValueTime x e (fun i => (e i).first (p i) (h i)) := by
  refine WordTime.firstFin (fun i j => truthBit (p i ((e i).elem j))) count
    test.atIndex (fun i => (e i).rank ((e i).first (p i) (h i))) ?_
  intro i
  apply firstFin_iff.mpr
  constructor
  · exact (truthBit_iff _).mpr (by
      simpa [Numbering.rank] using (e i).first_spec (p i) (h i))
  · intro j hj
    apply Bool.eq_false_iff.mpr
    intro hit
    have least := (e i).first_min (p i) (h i) ((truthBit_iff _).mp hit)
    exact (not_lt_of_ge (by simpa [Numbering.rank] using least)) hj

#print axioms Numbering.first
#print axioms Numbering.first_spec
#print axioms Numbering.first_min
#print axioms TestTime.any
#print axioms TestTime.all
#print axioms TestTime.first

end Andreev.Bit
