import FilterTime

namespace Andreev.Bit

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}

/-- Read a unary rank as a symbol of a fixed finite alphabet. -/
theorem ValueTime.toSymbol {S : Type} [Fintype S] {d : Numbering S} {a : I → S}
    (h : ValueTime x (fun _ => d) a) : WordTime x (fun i => [a i]) := by
  refine ((Andreev.Unroll.finSymbol_time h).trans (WordTime.symbol _ (fun j => [d.elem j]))).congr
    (fun _ => rfl) ?_
  intro i
  simp [Numbering.rank]

/-- Write a symbol of a fixed finite alphabet as its unary rank. -/
theorem WordTime.toValue {S : Type} [Fintype S] {a : I → S}
    (h : WordTime x (fun i => [a i])) (d : Numbering S) :
    ValueTime x (fun _ => d) a :=
  h.trans (WordTime.symbol a (fun b => marks (d.rank b).val))

def Numbering.bool : Numbering Bool := Numbering.ofEquiv finTwoEquiv

@[simp] theorem Numbering.bool_rank_false : Numbering.bool.rank false = (0 : Fin 2) := rfl

@[simp] theorem Numbering.bool_rank_true : Numbering.bool.rank true = (1 : Fin 2) := rfl

private theorem truthBit_bool (b : Bool) : truthBit (b = true) = b :=
  Bool.eq_iff_iff.mpr (truthBit_iff _)

variable {V : I → Type} {e : ∀ i, Numbering (V i)} {a : ∀ i, V i → Bool}

theorem TestTime.ofBools (h : WordTime x (fun i => List.ofFn (fun j => a i ((e i).elem j)))) :
    TestTime x e (fun i v => a i v = true) := by
  unfold TestTime
  simpa only [truthBit_bool] using h

theorem TestTime.toBools (h : TestTime x e (fun i v => a i v = true)) :
    WordTime x (fun i => List.ofFn (fun j => a i ((e i).elem j))) := by
  unfold TestTime at h
  simpa only [truthBit_bool] using h

private theorem boolSizeTime : SizeTime x (fun _ => Numbering.bool) :=
  WordTime.fixed x (marks 2)

theorem TestTime.toMap (h : TestTime x e (fun i v => a i v = true)) (sz : SizeTime x e) :
    MapTime x e (fun _ => Numbering.bool) a := by
  refine MapTime.build a sz boolSizeTime ?_
  intro J B _ y s v env arg
  have hv := (h.pull s env).apply arg
  simp only [truthBit_bool] at hv
  exact hv.toValue Numbering.bool

theorem MapTime.toTest (h : MapTime x e (fun _ => Numbering.bool) a) (sz : SizeTime x e) :
    TestTime x e (fun i v => a i v = true) := by
  refine TestTime.build _ sz ?_
  intro J B _ y s v env arg
  have hv := (h.pull s env).apply boolSizeTime arg
  simpa only [truthBit_bool] using hv.toSymbol

#print axioms ValueTime.toSymbol
#print axioms WordTime.toValue
#print axioms Numbering.bool
#print axioms Numbering.bool_rank_false
#print axioms Numbering.bool_rank_true
#print axioms TestTime.ofBools
#print axioms TestTime.toBools
#print axioms TestTime.toMap
#print axioms MapTime.toTest

end Andreev.Bit
