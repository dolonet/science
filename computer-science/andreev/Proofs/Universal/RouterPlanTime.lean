import RouterSourceTime
import GeneratePlan

namespace Andreev.Bit.Compact

universe u

variable {I : Type u} {A : Type} [Fintype A] {x : I → List A} {s d : I → ℕ}

private theorem padZero {a : ∀ i, Fin (s i+1)}
    (arg : ValueTime x (fun i => Numbering.fin (s i+1)) a) :
    WordTime x (fun i => [truthBit (a i = 0)]) :=
  arg.eq (show ValueTime x (fun i => Numbering.fin (s i+1)) (fun _ => 0) from
    WordTime.fixed x (marks 0))

private def padPrev {n : ℕ} (a : Fin (n+1)) (h : a ≠ 0) : Fin n :=
  ⟨a.val-1, by
    have havePos : a.val ≠ 0 := fun eq => h (Fin.ext eq)
    omega⟩

private theorem padPrev_succ {n : ℕ} (a : Fin (n+1)) (h : a ≠ 0) : (padPrev a h).succ = a :=
  Fin.ext (by
    have havePos : a.val ≠ 0 := fun eq => h (Fin.ext eq)
    change a.val-1+1 = a.val
    omega)

theorem routerPadWireTime (t : LayoutTime x s d) (big : ∀ i, 2*s i < 2^(d i))
    {a : ∀ i, Fin (s i+1)} (arg : ValueTime x (fun i => Numbering.fin (s i+1)) a) (k : Fin 7) :
    ValueTime x (fun i => routerWireNumber (s i) (d i))
      (fun i => (routerPad (big i) (a i)).wire k) := by
  refine (padZero arg).truthCases ?_ ?_
  · let r := fun i : {i // a i = 0} => i.val
    let l := t.reindex r
    have output := ((WordTime.fixed (fun i => x (r i)) (marks 8)).mul l.bound).add
      (WordTime.fixed (fun i => x (r i)) (marks 2))
    have index : WordTime (fun i => x (r i)) (fun i => marks (rootOutput (big (r i))).val) :=
      output.congr (fun _ => rfl) (fun i => by
        change marks (8*s (r i)+2) = marks (4*(2*s (r i))+2)
        rw [← Nat.mul_assoc])
    exact routerWire_eq (routerSrcTime l (l.root _ index)) (fun i => by dsimp only; rw [i.property]; rfl)
  · let r := fun i : {i // a i ≠ 0} => i.val
    let l := t.reindex r
    let j i := padPrev (a (r i)) i.property
    have pred : ValueTime (fun i => x (r i)) (fun i => Numbering.fin (s (r i))) j :=
      (arg.reindex r).sub (WordTime.fixed _ (marks 1))
    have acc : ValueTime (fun i => x (r i)) (fun i => Numbering.fin (s (r i)+1))
        (fun i => (j i).castSucc) := pred
    have succEq (i : {i // a i ≠ 0}) : (j i).succ = a i.val := padPrev_succ _ _
    fin_cases k
    · exact routerWire_eq (routerAccTime l acc) (fun i => by dsimp only; rw [← succEq i]; rfl)
    · exact routerWire_eq (routerCfgTime (routerDataTapTime l pred false))
        (fun i => by dsimp only; rw [← succEq i]; rfl)
    · exact routerWire_eq (routerDatumTime l pred) (fun i => by dsimp only; rw [← succEq i]; rfl)
    · exact routerWire_eq (routerCfgTime (routerDataTapTime l pred true))
        (fun i => by dsimp only; rw [← succEq i]; rfl)
    all_goals exact routerWire_eq (routerOffTime l) (fun i => by dsimp only; rw [← succEq i]; rfl)

theorem routerPadTableTime (big : ∀ i, 2*s i < 2^(d i))
    {a : ∀ i, Fin (s i+1)} (arg : ValueTime x (fun i => Numbering.fin (s i+1)) a) :
    WordTime x (fun i => [(routerPad (big i) (a i)).table]) := by
  refine (padZero arg).truthCases ?_ ?_
  · refine (WordTime.fixed _ [fun v : Fin 7 → Bool => v 0]).congr (fun _ => rfl) ?_
    intro i
    rw [i.property]
    rfl
  · refine (WordTime.fixed _ [routerPadTable]).congr (fun _ => rfl) ?_
    intro i
    rw [← padPrev_succ (a i.val) i.property]
    rfl

theorem routerWireTime (t : LayoutTime x s d) (big : ∀ i, 2*s i < 2^(d i))
    {a : ∀ i, NetVertex (s i) (d i)} (arg : ValueTime x (fun i => netNumber (s i) (d i)) a)
    (k : Fin 7) :
    ValueTime x (fun i => routerWireNumber (s i) (d i)) (fun i => (routerRule (big i) (a i)).wire k) :=
  t.netCases arg
    (fun i v => marks ((routerWireNumber (s i) (d i)).rank ((routerRule (big i) v).wire k)).val)
    (fun _ r _ v => routerReturnWireTime (t.reindex r) v k)
    (fun _ r _ v => routerSourceWireTime (t.reindex r) v k)
    (fun _ r _ v => routerPadWireTime (t.reindex r) (fun j => big (r j)) v k)

theorem routerTableTime (t : LayoutTime x s d) (big : ∀ i, 2*s i < 2^(d i))
    {a : ∀ i, NetVertex (s i) (d i)} (arg : ValueTime x (fun i => netNumber (s i) (d i)) a) :
    WordTime x (fun i => [(routerRule (big i) (a i)).table]) :=
  t.netCases arg (fun i v => [(routerRule (big i) v).table])
    (fun _ r _ v => routerReturnTableTime (t.reindex r) v)
    (fun _ r _ v => routerSourceTableTime (t.reindex r) v)
    (fun _ r _ v => routerPadTableTime (fun j => big (r j)) v)

theorem routerPlanTime (t : LayoutTime x s d) (big : ∀ i, 2*s i < 2^(d i)) :
    PlanTime x (fun i => netNumber (s i) (d i)) (fun i => routerPlan (big i)) := by
  refine ⟨routerInputSize t, t.nodes, ?_, ?_, ?_, ?_⟩
  · have last : ValueTime x (fun i => Numbering.fin (s i+1)) (fun i => Fin.last (s i)) := t.bound
    exact ValueTime.inr t.lanes (ValueTime.inr t.lanes last)
  · intro J B _ y r v env arg
    exact (t.pull r env).keyTime arg
  · intro J B _ y r v env arg
    exact routerTableTime (t.pull r env) (fun j => big (r j)) arg
  · intro k
    refine MapTime.build _ t.nodes (t.nodes.planWire (routerInputSize t)) ?_
    intro J B _ y r v env arg
    exact routerWireTime (t.pull r env) (fun j => big (r j)) arg k

#print axioms routerPlanTime

end Andreev.Bit.Compact
