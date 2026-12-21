import OddRules
import SiteTime
import SumDomain

namespace Andreev.OddPack

open Andreev.Bit

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {s d : I → ℕ} {a b : ∀ i, SiteRecord (d i)} {m : I → Bool}

theorem view_time (l : LayoutTime x s d)
    (left : MapTime x (fun i => Andreev.Bit.signalNumber (d i)) (fun _ => Numbering.bool)
      (fun i q => a i q.1 q.2))
    (right : MapTime x (fun i => Andreev.Bit.signalNumber (d i)) (fun _ => Numbering.bool)
      (fun i q => b i q.1 q.2))
    (bit : WordTime x (fun i => [m i])) :
    MapTime x (fun i => panelNumber (d i)) (fun _ => Numbering.bool)
      (fun i => makeView (a i) (b i) (m i)) := by
  have two : SizeTime x (fun _ => Numbering.bool) := WordTime.fixed x _
  have one : SizeTime x (fun _ => Numbering.fin 1) := WordTime.fixed x _
  have signal := l.signalSize
  have pair := two.prod signal
  have tail := pair.sum (two.prod two)
  refine MapTime.sumDom pair (one.sum tail) two ?_ ?_
  · refine MapTime.build _ pair two ?_
    intro J B _ y r v env hv
    have width := signal.pull r env
    have rest := hv.snd width
    refine ((hv.fst width).toSymbol.finiteCases ?_).toValue Numbering.bool
    intro flag
    cases flag
    · let f : {j : J // (v j).1 = false} → J := Subtype.val
      have word := WordTime.self (fun j => y (f j))
      refine (((left.pull r env).pull f word).apply ((two.pull r env).reindex f)
        (rest.reindex f)).toSymbol.congr (fun _ => rfl) ?_
      intro j
      simp only [makeView, j.property, Bool.false_eq_true, if_false]
    · let f : {j : J // (v j).1 = true} → J := Subtype.val
      have word := WordTime.self (fun j => y (f j))
      refine (((right.pull r env).pull f word).apply ((two.pull r env).reindex f)
        (rest.reindex f)).toSymbol.congr (fun _ => rfl) ?_
      intro j
      simp only [makeView, j.property, if_true]
  · refine MapTime.sumDom one tail two ?_ ?_
    · refine MapTime.build _ one two ?_
      intro J B _ y r _ env _
      exact (env.trans (bit.reindex r)).toValue Numbering.bool
    · refine MapTime.build _ tail two ?_
      intro J B _ y _ _ _ _
      exact (WordTime.fixed y [false]).toValue Numbering.bool

theorem panel_xor_time (l : LayoutTime x s d) {u v : ∀ i, SiteView (d i)}
    (left : MapTime x (fun i => panelNumber (d i)) (fun _ => Numbering.bool) u)
    (right : MapTime x (fun i => panelNumber (d i)) (fun _ => Numbering.bool) v) :
    MapTime x (fun i => panelNumber (d i)) (fun _ => Numbering.bool)
      (fun i j => xor (u i j) (v i j)) := by
  have two : SizeTime x (fun _ => Numbering.bool) := WordTime.fixed x _
  refine MapTime.build _ l.panelSize two ?_
  intro J B _ y r j env hj
  have b₁ := ((left.pull r env).apply (two.pull r env) hj).toSymbol
  have b₂ := ((right.pull r env).apply (two.pull r env) hj).toSymbol
  refine (b₁.finiteCases ?_).toValue Numbering.bool
  intro flag
  refine ((b₂.reindex Subtype.val).trans (WordTime.symbol _ (fun c => [xor flag c]))).congr
    (fun _ => rfl) ?_
  intro k
  rw [k.property]

#print axioms Andreev.OddPack.view_time
#print axioms Andreev.OddPack.panel_xor_time

end Andreev.OddPack
