import RouterPlan
import TapTime
import LaneSiteTime
import NetCases

namespace Andreev.Bit.Compact

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A} {s d : I → ℕ}

private theorem fixedSize (n : ℕ) : SizeTime x (fun _ => Numbering.fin n) :=
  WordTime.fixed x (marks n)
private theorem bitSize : SizeTime x (fun _ => Numbering.bool) := WordTime.fixed x (marks 2)
private theorem oneSize : SizeTime x (fun _ => Numbering.ofEquiv finOneEquiv) :=
  WordTime.fixed x (marks 1)
private theorem bitValue (b : Bool) : ValueTime x (fun _ => Numbering.bool) (fun _ => b) :=
  WordTime.fixed x _

theorem routerInputSize (t : LayoutTime x s d) :
    WordTime x (fun i => marks (routerInputs (s i) (d i))) :=
  t.tapSize.add t.bound

variable (t : LayoutTime x s d)

theorem routerCfgTime {j : ∀ i, Tap (s i) (d i)}
    (arg : ValueTime x (fun i => tapNumber (s i) (d i)) j) :
    ValueTime x (fun i => PlanWire.order (routerInputs (s i) (d i)) (netNumber (s i) (d i)))
      (fun i => routerCfg (j i)) := by
  apply ValueTime.inl
  exact arg

theorem routerDatumTime {j : ∀ i, Fin (s i)}
    (arg : ValueTime x (fun i => Numbering.fin (s i)) j) :
    ValueTime x (fun i => PlanWire.order (routerInputs (s i) (d i)) (netNumber (s i) (d i)))
      (fun i => routerDatum (j i)) := by
  apply ValueTime.inl
  exact t.tapSize.add arg

theorem routerOffTime :
    ValueTime x (fun i => PlanWire.order (routerInputs (s i) (d i)) (netNumber (s i) (d i)))
      (fun _ => routerOff) :=
  ValueTime.inr (routerInputSize t) (ValueTime.inl (WordTime.fixed x (marks 0)))

theorem routerRetTime {a : ∀ i, Lane (d i)}
    (arg : ValueTime x (fun i => laneNumber (d i)) a) :
    ValueTime x (fun i => PlanWire.order (routerInputs (s i) (d i)) (netNumber (s i) (d i)))
      (fun i => routerRet (a i)) :=
  ValueTime.inr (routerInputSize t) (ValueTime.inr oneSize (ValueTime.inl arg))

theorem routerSrcTime {a : ∀ i, Lane (d i)}
    (arg : ValueTime x (fun i => laneNumber (d i)) a) :
    ValueTime x (fun i => PlanWire.order (routerInputs (s i) (d i)) (netNumber (s i) (d i)))
      (fun i => routerSrc (a i)) :=
  ValueTime.inr (routerInputSize t) (ValueTime.inr oneSize (ValueTime.inr t.lanes (ValueTime.inl arg)))

theorem routerAccTime {a : ∀ i, Fin (s i+1)}
    (arg : ValueTime x (fun i => Numbering.fin (s i+1)) a) :
    ValueTime x (fun i => PlanWire.order (routerInputs (s i) (d i)) (netNumber (s i) (d i)))
      (fun i => routerAcc (a i)) :=
  ValueTime.inr (routerInputSize t) (ValueTime.inr oneSize (ValueTime.inr t.lanes (ValueTime.inr t.lanes arg)))

private def innerNumber (d : ℕ) : Numbering (Inner d) :=
  (Numbering.fin d).prod (Numbering.fin (2^d))

private theorem innerSize : SizeTime x (fun i => innerNumber (d i)) :=
  (SizeTime.fin t.depth).prod (SizeTime.fin t.blocks)

private theorem controlSize : SizeTime x (fun i => (innerNumber (d i)).prod (Numbering.fin 6)) :=
  (innerSize t).prod (fixedSize 6)

private theorem maskSize : SizeTime x
    (fun i => (innerNumber (d i)).prod (Numbering.bool.prod ((Numbering.fin 2).prod Numbering.bool))) :=
  (innerSize t).prod (bitSize.prod ((fixedSize 2).prod bitSize))

private theorem leafSize : SizeTime x (fun i => (Numbering.fin (2^(d i))).prod (Numbering.fin 5)) :=
  (SizeTime.fin t.blocks).prod (fixedSize 5)

private theorem gateSize : SizeTime x
    (fun i => (Numbering.fin (s i+1)).prod (Numbering.bool.prod Numbering.bool)) :=
  (SizeTime.fin (t.bound.add (WordTime.fixed x (marks 1)))).prod (bitSize.prod bitSize)

theorem routerWordTime {a : ∀ i, Lane (d i)} (pos : ValueTime x (fun i => laneNumber (d i)) a) :
    ValueTime x (fun i => Numbering.fin (2^(d i))) (fun i => (a i).cell.1) :=
  (pos.cell t.depth t.width).fst (fixedSize 64)

private theorem innerTime {a : ∀ i, Lane (d i)} (pos : ValueTime x (fun i => laneNumber (d i)) a)
    (nz : ∀ i, 0 < (a i).h) :
    ValueTime x (fun i => innerNumber (d i)) (fun i => routerInner (a i) (nz i)) :=
  ValueTime.pair
    (e := fun i => Numbering.fin (d i)) (f := fun i => Numbering.fin (2^(d i)))
    (t.depth.sub (pos.height t.width)) (routerWordTime t pos) t.blocks

private theorem pairTime {a : ∀ i, Lane (d i)} (pos : ValueTime x (fun i => laneNumber (d i)) a) :
    ValueTime x (fun _ => Numbering.fin 2) (fun i => routerPair (a i)) :=
  ((pos.position t.width).div (WordTime.fixed x (marks 2))).mod (WordTime.fixed x (marks 2))

theorem routerControlTapTime {a : ∀ i, Lane (d i)} (pos : ValueTime x (fun i => laneNumber (d i)) a)
    (nz : ∀ i, 0 < (a i).h) (k : Fin 3) :
    ValueTime x (fun i => tapNumber (s i) (d i)) (fun i => routerControlTap (a i) (nz i) k) := by
  have digit : ValueTime x (fun _ => Numbering.fin 6) (fun i => pairKey (routerPair (a i)) k) :=
    ((WordTime.fixed x (marks 3)).mul (pairTime t pos)).add (WordTime.fixed x (marks k.val))
  exact ValueTime.inl ((innerTime t pos nz).pair digit (fixedSize 6))

theorem routerMaskTapTime {a : ∀ i, Lane (d i)} (pos : ValueTime x (fun i => laneNumber (d i)) a)
    (nz : ∀ i, 0 < (a i).h) {b : I → Bool} (flag : ValueTime x (fun _ => Numbering.bool) b)
    (direction : Bool) :
    ValueTime x (fun i => tapNumber (s i) (d i)) (fun i => routerMaskTap (a i) (nz i) (b i) direction) := by
  have pairFlag := (pairTime t pos).pair (bitValue direction) bitSize
  have parts := flag.pair pairFlag ((fixedSize 2).prod bitSize)
  exact ValueTime.inr (controlSize t)
    ((innerTime t pos nz).pair parts (bitSize.prod ((fixedSize 2).prod bitSize))).inl

theorem routerLeafTapTime {a : ∀ i, Lane (d i)} (pos : ValueTime x (fun i => laneNumber (d i)) a)
    {j : Fin 4} (k : Fin (swapLeafWidth j)) :
    ValueTime x (fun i => tapNumber (s i) (d i)) (fun i => routerLeafTap (a i) k) := by
  have digit : ValueTime x (fun _ => Numbering.fin 5) (fun _ => leafKey k) :=
    WordTime.fixed x (marks (leafKey k).val)
  exact ValueTime.inr (controlSize t) (ValueTime.inr (maskSize t)
    ((routerWordTime t pos).pair digit (fixedSize 5)).inl)

theorem routerGateTapTime {i : ∀ q, Fin (s q+1)} (pos : ValueTime x (fun q => Numbering.fin (s q+1)) i)
    (a b : Bool) :
    ValueTime x (fun q => tapNumber (s q) (d q)) (fun q => routerGateTap (i q) a b) := by
  exact ValueTime.inr (controlSize t) (ValueTime.inr (maskSize t) (ValueTime.inr (leafSize t)
    (pos.pair ((bitValue a).pair (bitValue b) bitSize) (bitSize.prod bitSize)).inl))

theorem routerDataTapTime {i : ∀ q, Fin (s q)} (pos : ValueTime x (fun q => Numbering.fin (s q)) i)
    (b : Bool) :
    ValueTime x (fun q => tapNumber (s q) (d q)) (fun q => routerDataTap (i q) b) :=
  ValueTime.inr (controlSize t) (ValueTime.inr (maskSize t) (ValueTime.inr (leafSize t)
    (ValueTime.inr (gateSize t) (pos.pair (bitValue b) bitSize))))

#print axioms routerInputSize
#print axioms routerControlTapTime
#print axioms routerMaskTapTime
#print axioms routerLeafTapTime
#print axioms routerGateTapTime
#print axioms routerDataTapTime

end Andreev.Bit.Compact
