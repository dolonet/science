import SiteInputs
import ViewBits
import SumDomain

namespace Andreev.Bit

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {s d : I → ℕ} {p : ∀ i, Panel (d i)} {u : ∀ i, Fin (s i) → Bool}
  {z : ∀ i, Records (d i)} {a : ∀ i, PackSite (d i)}

private theorem privateInputTime (t : PanelInputTime x s d p u)
    (arg : ValueTime x (fun i => siteNumber (d i)) a) :
    WordTime x (fun i => [truthBit (privateInput (u i) (a i) = true)]) := by
  let hit (i : I) (j : Fin (s i)) := rootSite (d i) j.val = a i ∧ u i j = true
  have count : SizeTime x (fun i => Numbering.fin (s i)) := t.layout.bound
  have tests : TestTime x (fun i => Numbering.fin (s i)) hit := by
    refine TestTime.build hit count ?_
    intro J B _ y r j env idx
    have widen : ValueTime y (fun i => Numbering.fin (2 ^ d (r i)))
        (fun i => ⟨(j i).val, by have := t.big (r i); omega⟩) := idx
    have root := (t.layout.pull r env).rootSite widen
    exact (root.eq (arg.pull r env)).truthAnd ((t.input.pull r env).apply idx)
  refine (tests.any count).congr (fun _ => rfl) ?_
  intro i
  simp only [privateInput, truthBit_iff, hit]

/-- Read the two child records and private input before applying the panel bits. -/
theorem PanelInputTime.signalPanelAt (t : PanelInputTime x s d p u) (zt : RecordsTime x d z)
    (arg : ValueTime x (fun i => siteNumber (d i)) a) :
    MapTime x (fun i => panelNumber (d i)) (fun _ => Numbering.bool)
      (fun i => signalPanel (z i) (u i) (a i)) := by
  have bit : SizeTime x (fun _ => Numbering.bool) := WordTime.fixed x _
  have one : SizeTime x (fun _ => Numbering.fin 1) := WordTime.fixed x _
  have pair := bit.prod t.layout.signalSize
  have controls := pair.sum (bit.prod bit)
  refine TestTime.toMap ?_ t.layout.panelSize
  refine TestTime.sumDom pair (one.sum controls) ?_ ?_
  · refine TestTime.build _ pair ?_
    intro J B _ y r v env hv
    have width := t.layout.signalSize.pull r env
    have site := arg.pull r env
    have rest := hv.snd width
    refine (hv.fst width).toSymbol.finiteCases ?_
    intro b
    let forget : {j : J // (v j).1 = b} → J := Subtype.val
    have next := ValueTime.nextSite (site.pull forget (WordTime.self _))
      (((t.layout.pull r env).width).reindex forget) b
    have entry := next.pair (rest.reindex forget) (width.reindex forget)
    have records := (TestTime.pull zt r env).pull forget (WordTime.self _)
    refine (records.apply entry).congr (fun _ => rfl) ?_
    intro j
    simp only [signalPanel, j.property]
  · refine TestTime.sumDom one controls ?_ ?_
    · refine TestTime.build _ one ?_
      intro J B _ y r _ env _
      exact privateInputTime (t.pull r env) (arg.pull r env)
    · refine TestTime.build _ controls ?_
      intro J B _ y r _ _ _
      exact WordTime.fixed y [truthBit (false = true)]

theorem PanelInputTime.atSite (t : PanelInputTime x s d p u) (zt : RecordsTime x d z)
    (arg : ValueTime x (fun i => siteNumber (d i)) a) :
    SiteTime x s d a (fun i => z i (a i)) (fun i => observed (z i) (u i) (p i) (a i)) := by
  have bit : SizeTime x (fun _ => Numbering.bool) := WordTime.fixed x _
  refine ⟨t.layout, arg, ?_, ?_⟩
  · refine TestTime.toMap ?_ t.layout.signalSize
    refine TestTime.build _ t.layout.signalSize ?_
    intro J B _ y r _ env v
    exact (TestTime.pull zt r env).apply ((arg.pull r env).pair v (t.layout.signalSize.pull r env))
  · have signal := t.signalPanelAt zt arg
    have panel := t.panel.toMap (t.layout.siteSize.prod t.layout.panelSize)
    refine MapTime.build _ t.layout.panelSize bit ?_
    intro J B _ y r v env hv
    have out := bit.pull r env
    have raw := ((signal.pull r env).apply out hv).toSymbol
    have control := ((panel.pull r env).apply out
      ((arg.pull r env).pair hv (t.layout.panelSize.pull r env))).toSymbol
    refine (raw.finiteCases ?_).toValue Numbering.bool
    intro b
    refine ((control.reindex Subtype.val).trans (WordTime.symbol _ (fun c => [xor b c]))).congr
      (fun _ => rfl) ?_
    intro j
    rw [observed, j.property]

#print axioms Andreev.Bit.PanelInputTime.signalPanelAt
#print axioms Andreev.Bit.PanelInputTime.atSite

end Andreev.Bit
