import PairSolve

namespace Andreev.Bit

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {E : I → Type} {n : ∀ i, Numbering (E i)}
  {R : ∀ i, Bool → E i → E i → Prop}

def ConflictTime (x : I → List A) (n : ∀ i, Numbering (E i))
    (R : ∀ i, Bool → E i → E i → Prop) : Prop :=
  TestTime x (fun i => pairOrder (n i)) (fun i a => R i a.1 a.2.1 a.2.2)

theorem ConflictTime.system (h : ConflictTime x n R) (size : SizeTime x n) :
    MatrixTime x (fun i => pairOrder (n i)) n (fun _ => bitField)
      (fun i => pairSystem (R i)) := by
  classical
  have field : FieldTime x (fun _ => bitField) := FieldTime.fixedField bitField
  refine MatrixTime.build _ (SizeTime.flag.prod (size.prod size)) size field.size ?_
  intro J B _ y s a e env row col
  have sz := size.pull s env
  have pair := row.snd (sz.prod sz)
  have f := field.pull s env
  have lhs := ValueTime.iteProp (col.eq (pair.fst sz)) f.one f.zero
  have rhs := ValueTime.iteProp (col.eq (pair.snd sz)) f.one f.zero
  have r := ((show TestTime _ _ _ from h).pull s env).apply row
  exact ValueTime.iteProp r (f.add lhs rhs) f.zero

theorem ConflictTime.colors [∀ i, Fintype (E i)] (h : ConflictTime x n R)
    (size : SizeTime x n) :
    MapTime x n (fun _ => Numbering.bool) (fun i => pairColor (R i) (n i)) := by
  classical
  have field : FieldTime x (fun _ => bitField) := FieldTime.fixedField bitField
  have rows : SizeTime x (fun i => pairOrder (n i)) := SizeTime.flag.prod (size.prod size)
  have rhs : MapTime x (fun i => pairOrder (n i)) (fun _ => bitField)
      (fun i => pairTarget (R i)) := by
    refine MapTime.build _ rows field.size ?_
    intro J B _ y s a env row
    have test := ((show TestTime _ _ _ from h).pull s env).apply row
    have f := field.pull s env
    exact ValueTime.iteProp test f.one f.zero
  have sol := (h.system size).solution rows size field rhs
  refine MapTime.build _ size SizeTime.flag ?_
  intro J B _ y s e env arg
  have f := field.pull s env
  exact (((sol.pull s env).apply f.size arg).eq f.one).toValue Numbering.bool

#print axioms ConflictTime.system
#print axioms ConflictTime.colors

end Andreev.Bit
