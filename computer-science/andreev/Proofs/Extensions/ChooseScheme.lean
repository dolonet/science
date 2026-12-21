import SchemeTime

namespace Andreev.Bit

open DG285.Plane

private def bitIndex : Bool ↪ Fin 2 where
  toFun b := if b then 1 else 0
  inj' := by
    intro x y
    cases x <;> cases y <;> decide

private def recordIndex : DG285.Grid.Record ↪ Fin 8 where
  toFun r := ⟨(if r.left then 4 else 0) + (if r.right then 2 else 0) +
    (if r.result then 1 else 0), by
    obtain ⟨l, r, v⟩ := r
    cases l <;> cases r <;> cases v <;> decide⟩
  inj' := by
    rintro ⟨l, r, v⟩ ⟨l', r', v'⟩
    cases l <;> cases r <;> cases v <;> cases l' <;> cases r' <;> cases v' <;> decide

/-- Choose line coordinates and symbol codes from the initial numbering indices. -/
theorem SizeTime.gridScheme {I : Type*} {A : Type} [Fintype A] {x : I → List A}
    {F : I → Type} [∀ i, Fintype (F i)] {f : ∀ i, Numbering (F i)} {s : I → ℕ}
    (h : SizeTime x f) (size : WordTime x (fun i => marks (s i)))
    (hs : ∀ i, 2 ≤ s i) (big : ∀ i, 8 * (s i - 1) < Fintype.card (F i)) :
    ∃ u : ∀ i, Scheme (F i) (s i), SchemeTime x f u := by
  have room (i : I) : 8 * (s i - 1) < (f i).size := by
    rw [Numbering.size_card]
    exact big i
  have lineRoom (i : I) : s i ≤ (f i).size := by
    have := hs i
    have := room i
    omega
  have recordRoom (i : I) : 8 ≤ (f i).size := by
    have := hs i
    have := room i
    omega
  let initial (i : I) {m : ℕ} (hm : m ≤ (f i).size) :=
    (Fin.castLEEmb hm).trans (f i).elem.toEmbedding
  have rankInitial (i : I) {m : ℕ} (hm : m ≤ (f i).size) (j : Fin m) :
      ((f i).rank (initial i hm j)).val = j.val := by
    change ((f i).elem.symm ((f i).elem (Fin.castLE hm j))).val = j.val
    rw [Equiv.symm_apply_apply]
    rfl
  have lineTime : MapTime x (fun i => Numbering.fin (s i)) f
      (fun i => initial i (lineRoom i)) := by
    refine MapTime.build _ size h ?_
    intro J B _ y r j _env idx
    refine idx.congr (fun _ => rfl) (fun k => ?_)
    change marks (j k).val = marks (((f (r k)).rank
      (initial (r k) (lineRoom (r k)) (j k))).val)
    rw [rankInitial]
  have codeTime {m : ℕ} (hm : ∀ i, m ≤ (f i).size) (j : Fin m) :
      ValueTime x f (fun i => initial i (hm i) j) := by
    refine (WordTime.fixed x (marks j.val)).congr (fun _ => rfl) (fun i => ?_)
    change marks j.val = marks (((f i).rank (initial i (hm i) j)).val)
    rw [rankInitial]
  exact ⟨fun i => ⟨initial i (lineRoom i), initial i (lineRoom i),
      bitIndex.trans (initial i ((hs i).trans (lineRoom i))),
      recordIndex.trans (initial i (recordRoom i))⟩,
    ⟨size, lineTime, lineTime, fun b => codeTime (fun i => (hs i).trans (lineRoom i)) (bitIndex b),
      fun r => codeTime recordRoom (recordIndex r)⟩⟩

#print axioms Andreev.Bit.SizeTime.gridScheme

end Andreev.Bit
