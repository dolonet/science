import RouterTapTime

namespace Andreev.Bit.Compact

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A} {s d : I → ℕ}

abbrev routerWireNumber (s d : ℕ) :=
  PlanWire.order (routerInputs s d) (netNumber s d)

theorem routerWire_eq {w u : ∀ i, RouterWire (s i) (d i)}
    (time : ValueTime x (fun i => routerWireNumber (s i) (d i)) w) (eq : ∀ i, w i = u i) :
    ValueTime x (fun i => routerWireNumber (s i) (d i)) u :=
  time.congr (fun _ => rfl) (fun i => by rw [eq i])

private theorem leafSelectWireTime (t : LayoutTime x s d) (v : I → ℕ)
    (vt : ∀ i, v i < 2^(d i-0)) (j : Fin 4)
    (pos : ValueTime x (fun i => laneNumber (d i)) (fun i => atLane (Nat.zero_le (d i)) (vt i) j))
    (b : Bool) :
    ValueTime x (fun i => routerWireNumber (s i) (d i))
      (fun i => routerLeafSelectWire (vt i) j b) := by
  by_cases has : b.toNat < swapLeafWidth j
  · exact routerWire_eq (routerCfgTime (routerLeafTapTime t pos ⟨b.toNat,has⟩))
      (fun i => by rw [routerLeafSelectWire, dif_pos has])
  · exact routerWire_eq (routerOffTime t) (fun i => by rw [routerLeafSelectWire, dif_neg has])

private theorem leafDataWireTime (t : LayoutTime x s d) (v : I → ℕ)
    (vt : ∀ i, v i < 2^(d i-0)) (j c : Fin 4)
    (pos : ValueTime x (fun i => laneNumber (d i)) (fun i => atLane (Nat.zero_le (d i)) (vt i) j)) :
    ValueTime x (fun i => routerWireNumber (s i) (d i))
      (fun i => routerLeafDataWire (vt i) j c) := by
  by_cases has : 1 ≤ c.val ∧ c.val ≤ j.val
  · let target i := atLane (Nat.zero_le (d i)) (vt i) ⟨c.val-1, by change c.val-1 < 4; omega⟩
    have read : ValueTime x (fun i => laneNumber (d i)) target :=
      ValueTime.lane target t.width (WordTime.fixed x (marks 0)) (pos.path t.width)
        (WordTime.fixed x (marks (c.val-1)))
    exact routerWire_eq (routerSrcTime t read) (fun i => by rw [routerLeafDataWire, if_pos has])
  · exact routerWire_eq (routerOffTime t) (fun i => by rw [routerLeafDataWire, if_neg has])

private theorem leafWireTime (t : LayoutTime x s d) (v : I → ℕ)
    (vt : ∀ i, v i < 2^(d i-0)) (j : Fin 4)
    (pos : ValueTime x (fun i => laneNumber (d i)) (fun i => atLane (Nat.zero_le (d i)) (vt i) j))
    (k : Fin 7) :
    ValueTime x (fun i => routerWireNumber (s i) (d i)) (fun i => routerLeafWire (vt i) j k) := by
  fin_cases k
  · exact leafSelectWireTime t v vt j pos false
  · exact leafSelectWireTime t v vt j pos true
  · exact leafDataWireTime t v vt j 1 pos
  · exact leafDataWireTime t v vt j 2 pos
  · exact leafDataWireTime t v vt j 3 pos
  · exact routerOffTime t
  · exact routerOffTime t

private theorem localWireTime (t : LayoutTime x s d) {a : ∀ i, Lane (d i)}
    (pos : ValueTime x (fun i => laneNumber (d i)) a) :
    ValueTime x (fun i => routerWireNumber (s i) (d i)) (fun i => routerLocalWire (a i)) := by
  have two := WordTime.fixed x (marks 2)
  have parity := ((pos.position t.width).mod two).equal (WordTime.fixed x (marks 1))
  have even := two.mul ((pos.position t.width).div two)
  have localLane := ValueTime.lane (fun i => routerLocal (a i)) t.width
    (pos.height t.width) (pos.path t.width) even
  refine parity.ofDecide.truthCases ?_ ?_
  · exact routerWire_eq (routerSrcTime (t.reindex Subtype.val) (localLane.reindex Subtype.val))
      (fun i => by
        change routerSrc (routerLocal (a i.val)) = routerLocalWire (a i.val)
        exact (if_pos i.property).symm)
  · exact routerWire_eq (routerOffTime (t.reindex Subtype.val))
      (fun i => by
        change routerOff = routerLocalWire (a i.val)
        exact (if_neg i.property).symm)

private theorem nodeWireTime (t : LayoutTime x s d) {a : ∀ i, Lane (d i)}
    (pos : ValueTime x (fun i => laneNumber (d i)) a) (nz : ∀ i, 0 < (a i).h) (k : Fin 7) :
    ValueTime x (fun i => routerWireNumber (s i) (d i)) (fun i => routerReturnWire (a i) (nz i) k) := by
  have mask (b : Bool) : ValueTime x (fun _ => Numbering.bool) (fun _ => b) := WordTime.fixed x _
  fin_cases k
  · exact routerCfgTime (routerControlTapTime t pos nz 1)
  · exact routerCfgTime (routerControlTapTime t pos nz 2)
  · exact localWireTime t pos
  · exact routerRetTime t (pos.child t.width nz false)
  · exact routerRetTime t (pos.child t.width nz true)
  · exact routerCfgTime (routerMaskTapTime t pos nz (mask false) true)
  · exact routerCfgTime (routerMaskTapTime t pos nz (mask true) true)

private theorem routerRetWire_node {depth size : ℕ} (a : Lane depth) (nz : 0 < a.h) (k : Fin 7) :
    routerReturnWire (s := size) a nz k = (routerRetRule a).wire k := by
  obtain ⟨h,_,_,_,_,_⟩ := a
  cases h
  · exact (Nat.not_lt_zero _ nz).elim
  · rfl

theorem routerReturnWireTime (t : LayoutTime x s d) {a : ∀ i, Lane (d i)}
    (pos : ValueTime x (fun i => laneNumber (d i)) a) (k : Fin 7) :
    ValueTime x (fun i => routerWireNumber (s i) (d i)) (fun i => (routerRetRule (a i)).wire k) := by
  refine ((pos.height t.width).equal (WordTime.fixed x (marks 0))).ofDecide.truthCases ?_ ?_
  · let J := {i // (a i).h = 0}
    let r : J → I := Subtype.val
    let j (i : J) : Fin 4 := ⟨(a (r i)).j,by
      have hp := (a i.val).pos
      rw [i.property] at hp
      exact hp⟩
    have js : ValueTime (fun i => x (r i)) (fun _ => Numbering.fin 4) j :=
      (pos.position t.width).reindex r
    apply js.toSymbol.finiteCases
    intro w
    let K := {i : J // j i = w}
    let back : K → I := r ∘ Subtype.val
    have vt (i : K) : (a (back i)).v < 2^(d (back i)-0) := by
      have path := (a i.val.val).path
      rw [i.val.property] at path
      exact path
    have same (i : K) : a (back i) = atLane (Nat.zero_le (d (back i))) (vt i) w :=
      Lane.ext _ _ i.val.property rfl (congrArg Fin.val i.property)
    have read : ValueTime (fun i => x (back i)) (fun i => laneNumber (d (back i)))
        (fun i => atLane (Nat.zero_le (d (back i))) (vt i) w) :=
      (pos.reindex back).congr (fun _ => rfl) (fun i => by rw [same i])
    exact routerWire_eq (leafWireTime (t.reindex back) (fun i => (a (back i)).v) vt w read k)
      (fun i => (congrArg (fun a => (routerRetRule (s := s (back i)) a).wire k) (same i)).symm)
  · let r : {i // (a i).h ≠ 0} → I := Subtype.val
    exact routerWire_eq
      (nodeWireTime (t.reindex r) (pos.reindex r) (fun i => Nat.pos_of_ne_zero i.property) k)
      (fun i => routerRetWire_node (a i.val) (Nat.pos_of_ne_zero i.property) k)

theorem routerReturnTableTime (t : LayoutTime x s d) {a : ∀ i, Lane (d i)}
    (pos : ValueTime x (fun i => laneNumber (d i)) a) :
    WordTime x (fun i => [(routerRetRule (s := s i) (a i)).table]) := by
  have leaf := (pos.height t.width).equal (WordTime.fixed x (marks 0))
  have odd := ((pos.position t.width).mod (WordTime.fixed x (marks 2))).equal
    (WordTime.fixed x (marks 1))
  refine (leaf.two odd (fun l p => if l then routerLeafTable else routerReturnTable p)).congr
    (fun _ => rfl) ?_
  intro i
  obtain ⟨h,_,_,_,_,_⟩ := a i
  cases h <;> rfl

#print axioms routerReturnWireTime
#print axioms routerReturnTableTime

end Andreev.Bit.Compact
