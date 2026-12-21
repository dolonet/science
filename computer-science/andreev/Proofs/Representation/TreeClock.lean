import TreeGrow

namespace Andreev.Bit

open Andreev.Routing (LEnd REnd)

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {K : I → Type} [∀ i, Field (K i)] [∀ i, DecidableEq (K i)]
  {z : ∀ i, Numbering (K i)} {c : ∀ i, K i}
  {S T : ∀ i, Finset (Option (K i))} {b : ∀ i, Option (K i)}

private theorem plantTest (field : FieldTime x z) (hc : ValueTime x z c)
    (nz : ∀ i, c i ≠ 0)
    (hs : TestTime x (fun i => (z i).option) (fun i a => a ∈ S i))
    (ht : TestTime x (fun i => (z i).option) (fun i a => a ∈ T i)) :
    TestTime x (fun i => (z i).option)
      (fun i => NewLeaf LEnd (REnd (c i)) (S i) (T i)) := by
  refine TestTime.build _ field.size.option ?_
  intro J B _ y s a env arg
  have fld := field.pull s env
  have size := fld.size.option
  have state : TestTime y (fun j => (z (s j)).option.prod (z (s j)).option)
      (fun j p => p.2 ∈ T (s j)) := by
    refine TestTime.build _ (size.prod size) ?_
    intro L C _ w u p old query
    exact ((ht.pull s env).pull u old).apply (query.snd (size.pull u old))
  have scale := hc.pull s env
  have left := fld.atLeft (U := fun j _ => T (s j)) scale (fun j => nz (s j)) state arg arg
  have right := fld.atRight (U := fun j _ => T (s j)) scale (fun j => nz (s j)) state arg arg
  have hit := (hs.pull s env).apply arg
  refine (hit.truthAnd
    ((left.truthAnd right.truthNot).truthOr (left.truthNot.truthAnd right))).congr
      (fun _ => rfl) ?_
  intro j
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [truthBit_iff, NewLeaf]
  tauto

private theorem plantOnce (field : FieldTime x z) (hc : ValueTime x z c)
    (nz : ∀ i, c i ≠ 0)
    (hs : TestTime x (fun i => (z i).option) (fun i a => a ∈ S i))
    (ht : TestTime x (fun i => (z i).option) (fun i a => a ∈ T i)) :
    TestTime x (fun i => (z i).option)
      (fun i a => a ∈ plantStep (z i).option LEnd (REnd (c i)) (S i) (T i)) := by
  let active (i : I) := ∃ a, NewLeaf LEnd (REnd (c i)) (S i) (T i) a
  have test := plantTest field hc nz hs ht
  have size := field.size.option
  refine (test.any size).truthCases ?_ ?_
  · let J := {i // active i}
    let s (j : J) := j.val
    have env := WordTime.self (fun j => x (s j))
    have step := (test.pull s env).first (size.pull s env) (fun j => j.property)
    refine TestTime.build
      (fun j a => a ∈ plantStep (z (s j)).option LEnd (REnd (c (s j))) (S (s j)) (T (s j)))
      (size.pull s env) ?_
    intro L C _ w u a old arg
    have eq := arg.eq (step.pull u old)
    have mem := ((ht.pull s env).pull u old).apply arg
    refine (eq.truthOr mem).congr (fun _ => rfl) ?_
    intro j
    simp only [plantStep, dif_pos (u j).property, Finset.mem_insert, s]
  · refine (ht.reindex Subtype.val).congr (fun _ => rfl) ?_
    intro j
    simp only [plantStep, dif_neg j.property]

/-- Tabulate membership after a full field-sized pass of tree extensions. -/
theorem FieldTime.plantTime [∀ i, Fintype (K i)]
    (field : FieldTime x z) (hc : ValueTime x z c) (nz : ∀ i, c i ≠ 0)
    (hs : TestTime x (fun i => (z i).option) (fun i a => a ∈ S i))
    (hb : ValueTime x (fun i => (z i).option) b) :
    TestTime x (fun i => (z i).option)
      (fun i a => a ∈ plant (z i).option LEnd (REnd (c i)) (S i) (b i)
        (Fintype.card (Option (K i)))) := by
  have size := field.size.option
  refine TestTime.fold size size.order
    (fun i j a => a ∈ plant (z i).option LEnd (REnd (c i)) (S i) (b i) j) ?_ ?_
  · refine TestTime.build _ size ?_
    intro J B _ y s a env arg
    simpa only [plant, Finset.mem_singleton] using arg.eq (hb.pull s env)
  · intro J B _ y s j env _pos state
    exact plantOnce (field.pull s env) (hc.pull s env) (fun r => nz (s r))
      (hs.pull s env) state

#print axioms Andreev.Bit.FieldTime.plantTime

end Andreev.Bit
