import FilterTime

open scoped BigOperators

namespace Andreev.Bit

/-- An element is novel when its image has not appeared at any earlier rank. -/
def Numbering.novel {V W : Type} (e : Numbering V) (a : V → W) (v : V) : Prop :=
  ∀ u, (e.rank u).val < (e.rank v).val → a u ≠ a v

theorem Numbering.novel_injective {V W : Type} (e : Numbering V) (a : V → W) :
    Function.Injective (fun v : {v // e.novel a v} => a v.val) := by
  intro u v hav
  rcases lt_trichotomy (e.rank u.val).val (e.rank v.val).val with h | h | h
  · exact False.elim (v.property u.val h hav)
  · exact Subtype.ext (e.elem.symm.injective (Fin.ext h))
  · exact False.elim (u.property v.val h hav.symm)

theorem Numbering.novel_size {V W : Type} (e : Numbering V) (a : V → W)
    {T : Type} [Fintype T] (pick : T → V)
    (hinj : Function.Injective (fun i => a (pick i))) :
    Fintype.card T ≤ (e.subtype (e.novel a)).size := by
  classical
  have rep (i : T) : ∃ v : {v // e.novel a v}, a v.val = a (pick i) := by
    let hasRank (n : ℕ) := ∃ v : V, (e.rank v).val = n ∧ a v = a (pick i)
    have hex : ∃ n, hasRank n := ⟨(e.rank (pick i)).val, pick i, rfl, rfl⟩
    obtain ⟨v, hRank, hImage⟩ := Nat.find_spec hex
    refine ⟨⟨v, ?_⟩, hImage⟩
    intro u hlt heq
    rw [hRank] at hlt
    exact Nat.find_min hex hlt ⟨u, rfl, heq.trans hImage⟩
  choose first hFirst using rep
  let rank := (e.subtype (e.novel a)).rank
  have hrank : Function.Injective (fun i => rank (first i)) := by
    intro i j h
    apply hinj
    change a (pick i) = a (pick j)
    rw [← hFirst i, ← hFirst j, (e.subtype (e.novel a)).elem.symm.injective h]
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ hrank

private theorem Numbering.novel_iff_count_zero {V W : Type} (e : Numbering V)
    (a : V → W) (v : V) :
    e.novel a v ↔ (∑ j : Fin e.size, (if truthBit (a (e.elem j) = a v ∧
        j.val < (e.rank v).val) then 1 else 0 : ℕ)) = 0 := by
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  simp only [Finset.mem_univ, true_implies]
  constructor
  · intro hn j
    have h : ¬ (a (e.elem j) = a v ∧ j.val < (e.rank v).val) := by
      rintro ⟨heq, hlt⟩
      exact hn (e.elem j) (by simpa only [Numbering.rank, Equiv.symm_apply_apply] using hlt) heq
    have hb := Bool.eq_false_iff.mpr (fun ht => h ((truthBit_iff _).mp ht))
    simp only [hb, Bool.false_eq_true, if_false]
  · intro hn u hlt heq
    have h := hn (e.rank u)
    simp [Numbering.rank, heq, show (e.elem.symm u).val < (e.elem.symm v).val from hlt] at h

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {V W : I → Type} {e : ∀ i, Numbering (V i)}

theorem TestTime.novel (sz : SizeTime x e) {a : ∀ i, V i → W i}
    (eq : TestTime x (fun i => (e i).prod (e i)) (fun i z => a i z.1 = a i z.2)) :
    TestTime x e (fun i => (e i).novel (a i)) := by
  refine TestTime.build _ sz ?_
  intro J B _ y s v env arg
  let K := (j : J) × Fin (e (s j)).size
  let input (k : K) := y k.1
  let idx (k : K) := marks k.2.val
  let hit (j : J) (k : Fin (e (s j)).size) :=
    a (s j) ((e (s j)).elem k) = a (s j) (v j) ∧ k.val < ((e (s j)).rank (v j)).val
  have old := WordTime.fst input idx
  have index := WordTime.snd input idx
  have prior : ValueTime (fun k : K => wordPair (input k) (idx k))
      (fun k => e (s k.1)) (fun k => (e (s k.1)).elem k.2) := by
    refine index.congr (fun _ => rfl) ?_
    intro k
    simp [idx, Numbering.rank]
  have cur : ValueTime (fun k : K => wordPair (input k) (idx k))
      (fun k => e (s k.1)) (fun k => v k.1) :=
    old.trans (arg.reindex Sigma.fst)
  have orig := old.trans (env.reindex Sigma.fst)
  have size := sz.pull (fun k : K => s k.1) orig
  have same := (eq.pull (fun k : K => s k.1) orig).apply (prior.pair cur size)
  have earlier : WordTime (fun k : K => wordPair (input k) (idx k))
      (fun k => [truthBit (k.2.val < ((e (s k.1)).rank (v k.1)).val)]) :=
    (index.lt cur).ofDecide
  have count := WordTime.sumFin (fun j k => if truthBit (hit j k) then 1 else 0)
    (sz.pull s env) (same.truthAnd earlier).truthCount
  refine (count.equal (WordTime.fixed y (marks 0))).ofDecide.congr (fun _ => rfl) ?_
  intro j
  congr 1
  exact congrArg truthBit (propext ((e (s j)).novel_iff_count_zero (a (s j)) (v j)).symm)

#print axioms Numbering.novel
#print axioms Numbering.novel_injective
#print axioms Numbering.novel_size
#print axioms TestTime.novel

end Andreev.Bit
