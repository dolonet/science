import GraphTable

namespace Andreev.Bit

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {K T : I → Type} {z : ∀ i, Numbering (K i)} {t : ∀ i, Numbering (T i)}
  {addr : ∀ i, T i → K i} {read : ∀ i, T i → K i → Bool}
  {test : ∀ i, T i → Bool → Prop} {S : ∀ i, K i → Set (K i)}

theorem TestTime.requireRows
    (cells : TestTime x (fun i => (z i).prod (z i)) (fun i p => p.2 ∈ S i p.1))
    (sz : SizeTime x z) (st : SizeTime x t) (addresses : MapTime x t z addr)
    (bits : TestTime x (fun i => (t i).prod (z i)) (fun i p => read i p.1 p.2 = true))
    (tests : ∀ b : Bool, TestTime x t (fun i a => test i a b)) :
    TestTime x (fun i => (z i).prod (z i))
      (fun i p => p.2 ∈ S i p.1 ∧ ∀ u, addr i u = p.1 → test i u (read i u p.2)) := by
  refine TestTime.build _ (sz.prod sz) ?_
  intro J B _ w s p env hp
  have fieldSize := sz.pull s env
  have row := hp.fst fieldSize
  have column := hp.snd fieldSize
  have rowSize := st.pull s env
  have checkRow : TestTime w (fun j => t (s j))
      (fun j u => addr (s j) u = (p j).1 → test (s j) u (read (s j) u (p j).2)) := by
    refine TestTime.build _ rowSize ?_
    intro L C _ y q u localEnv hu
    have inputEnv := localEnv.trans (env.reindex q)
    have localSize := sz.pull (s ∘ q) inputEnv
    have atRow := ((addresses.pull (s ∘ q) inputEnv).apply localSize hu).eq
      (row.pull q localEnv)
    have bit := (bits.pull (s ∘ q) inputEnv).apply (hu.pair (column.pull q localEnv) localSize)
    have accepts (b : Bool) := ((tests b).pull (s ∘ q) inputEnv).apply hu
    have accepted := (bit.truthAnd (accepts true)).truthOr
      (bit.truthNot.truthAnd (accepts false))
    refine (atRow.truthNot.truthOr accepted).congr (fun _ => rfl) ?_
    intro l
    apply congrArg (fun proposition : Prop => [truthBit proposition])
    apply propext
    cases h : read (s (q l)) (u l) (p (q l)).2 <;> simp [Function.comp_def, h, imp_iff_not_or]
  exact ((cells.pull s env).apply hp).truthAnd (checkRow.all rowSize)

#print axioms TestTime.requireRows

end Andreev.Bit
