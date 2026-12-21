import PresentedReadout

namespace Andreev.Bit

variable {I : Type*} {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  {x : I → List A}

theorem WordTime.two {a : I → B} {b : I → C}
    (l : WordTime x (fun t => [a t])) (r : WordTime x (fun t => [b t])) (f : B → C → D) :
    WordTime x (fun t => [f (a t) (b t)]) := by
  let step : Option B → B ⊕ C → Option B × List D := fun state ch =>
    match ch with
    | .inl y => (some y,[])
    | .inr z => (none,(state.map (fun y => f y z)).toList)
  exact (l.pair r).trans ((WordTime.stream _ none step (fun _ => [])).congr
    (fun _ => rfl) (fun _ => rfl))

theorem WordTime.listEq [DecidableEq B] {u v : I → List B}
    (l : WordTime x u) (r : WordTime x v) :
    WordTime x (fun t => [decide (u t = v t)]) := by
  let n (t : I) := (u t).length + (v t).length
  let test (t : I) (i : Fin (n t)) := decide ((u t).get? i.val = (v t).get? i.val)
  have size := (l.trans (WordTime.length u)).add (r.trans (WordTime.length v))
  refine (WordTime.allFin test size ?_).congr (fun _ => rfl) ?_
  · let J := (t : I) × Fin (n t)
    let env (j : J) := x j.1
    let pos (j : J) := marks j.2.val
    have old := WordTime.fst env pos
    have i := WordTime.snd env pos
    exact ((old.trans (l.reindex Sigma.fst)).lookup i).two
      ((old.trans (r.reindex Sigma.fst)).lookup i) (fun a b => decide (a = b))
  · intro t
    apply congrArg (fun b => [b])
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true, List.mem_finRange, true_implies, test, decide_eq_true_eq]
    constructor
    · intro h
      exact List.ext_get?' fun i hi => h ⟨i,by change i < (u t).length + (v t).length; omega⟩
    · intro h j
      rw [h]

#print axioms WordTime.two
#print axioms WordTime.listEq

end Andreev.Bit
