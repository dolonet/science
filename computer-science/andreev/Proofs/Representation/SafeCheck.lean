import SafePredicate

namespace Andreev.Bit

open Andreev.Routing (Good Separate touch)

private theorem safePaths_iff_pointwise {N K : Type} [Field K] [DecidableEq K]
    (a b : N → K) (c : K) (P : N → Finset (Option K)) :
    safePaths a b c P ↔
      (∀ p : N × Option K, p.2 ∉ P p.1 ∨ Good c p.2) ∧
        ∀ pq : (N × Option K) × (N × Option K),
          ¬ (Separate a b pq.1.1 pq.2.1 ∧ pq.1.2 ∈ P pq.1.1 ∧
            pq.2.2 ∈ P pq.2.1 ∧ pq.2.2 ∈ touch c pq.1.2) := by
  constructor
  · rintro ⟨good, apart⟩
    refine ⟨?_, ?_⟩
    · intro p
      by_cases hp : p.2 ∈ P p.1
      · exact Or.inr (good p.1 p.2 hp)
      · exact Or.inl hp
    · rintro ⟨p, q⟩ ⟨sep, hp, hq, ht⟩
      exact (Finset.disjoint_left.mp (apart p.1 q.1 sep) hq)
        (Finset.mem_biUnion.mpr ⟨p.2, hp, ht⟩)
  · rintro ⟨good, apart⟩
    refine ⟨?_, ?_⟩
    · intro i u hu
      exact (good (i, u)).resolve_left (fun h => h hu)
    · intro i j sep
      apply Finset.disjoint_left.mpr
      intro v hv htouch
      obtain ⟨u, hu, ht⟩ := Finset.mem_biUnion.mp htouch
      exact apart ((i, u), (j, v)) ⟨sep, hu, hv, ht⟩

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {N K : I → Type} [∀ i, Field (K i)] [∀ i, DecidableEq (K i)]
  {n : ∀ i, Numbering (N i)} {e : ∀ i, Numbering (K i)}
  {a b : ∀ i, N i → K i} {c : ∀ i, K i}
  {P : ∀ i, N i → Finset (Option (K i))}

/-- Check goodness of listed points and absence of contacts between separate rows. -/
theorem FieldTime.safeCheck (field : FieldTime x e) (hc : ValueTime x e c)
    (size : SizeTime x n) (ha : MapTime x n e a) (hb : MapTime x n e b)
    (paths : TestTime x (fun i => (n i).prod (e i).option)
      (fun i p => p.2 ∈ P i p.1)) :
    WordTime x (fun i => [truthBit (safePaths (a i) (b i) (c i) (P i))]) := by
  have pointSize := size.prod field.size.option
  have pairSize := pointSize.prod pointSize
  have goodTest : TestTime x (fun i => (n i).prod (e i).option)
      (fun i p => p.2 ∉ P i p.1 ∨ Good (c i) p.2) := by
    refine TestTime.build _ pointSize ?_
    intro J B _ y s p env arg
    have fld := field.pull s env
    have listed := (paths.pull s env).apply arg
    have good := fld.good (hc.pull s env) (arg.snd fld.size.option)
    exact listed.truthNot.truthOr good
  have apartTest : TestTime x
      (fun i => ((n i).prod (e i).option).prod ((n i).prod (e i).option))
      (fun i pq => ¬ (Separate (a i) (b i) pq.1.1 pq.2.1 ∧ pq.1.2 ∈ P i pq.1.1 ∧
        pq.2.2 ∈ P i pq.2.1 ∧ pq.2.2 ∈ touch (c i) pq.1.2)) := by
    refine TestTime.build _ pairSize ?_
    intro J B _ y s pq env arg
    have fld := field.pull s env
    have os := fld.size.option
    have ps := pointSize.pull s env
    have left := arg.fst ps
    have right := arg.snd ps
    have ai := (ha.pull s env).apply fld.size (left.fst os)
    have bi := (hb.pull s env).apply fld.size (left.fst os)
    have aj := (ha.pull s env).apply fld.size (right.fst os)
    have bj := (hb.pull s env).apply fld.size (right.fst os)
    have sep := (ai.eq aj).truthNot.truthAnd ((ai.eq bj).truthNot.truthAnd
      ((bi.eq aj).truthNot.truthAnd (bi.eq bj).truthNot))
    have listedLeft := (paths.pull s env).apply left
    have listedRight := (paths.pull s env).apply right
    have contact := fld.inTouch (hc.pull s env) (left.snd os) (right.snd os)
    exact (sep.truthAnd (listedLeft.truthAnd (listedRight.truthAnd contact))).truthNot
  refine ((goodTest.all pointSize).truthAnd (apartTest.all pairSize)).congr (fun _ => rfl) ?_
  intro i
  exact congrArg (fun p => [truthBit p])
    (propext (safePaths_iff_pointwise (a i) (b i) (c i) (P i)).symm)

#print axioms FieldTime.safeCheck

end Andreev.Bit
