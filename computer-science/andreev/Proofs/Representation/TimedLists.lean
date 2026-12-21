import TraceRows

namespace Andreev.Bit

open Polynomial Andreev.Comparison Andreev.Digits Andreev.PowerTest Multiplicative

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {K E T : I → Type} [∀ i, Field (K i)] [∀ i, Field (E i)] [∀ i, Fintype (K i)]
  {ι : ∀ i, K i →+* E i} {y : ∀ i, T i → K i} {e : ∀ i, T i}
  {V : ∀ i, Submodule (ZMod 3) (T i → ZMod 3)}
  {b : I → ZMod 3} {U : ∀ i, Finset (K i)} {D : I → ℕ}
  {k : ∀ i, Numbering (K i)} {t : ∀ i, Numbering (T i)} {z : ∀ i, Numbering (E i)}
  {a : ∀ i, TraceData (ι i) (y i) (e i) (V i) (b i) (U i) (D i)}

theorem TraceTime.cells (time : TraceTime x k z t a) (small : SizeTime x k) (field : FieldTime x z)
    (embed : MapTime x k z (fun i r => ι i r)) (addr : MapTime x t k y)
    (anchor : ValueTime x t e) :
    TestTime x (fun i => (k i).prod (k i)) (fun i p => p.2 ∈ (a i).row p.1) := by
  refine TestTime.build _ (small.prod small) ?_
  intro J B _ w s p env hp
  have fld := field.pull s env
  have sm := small.pull s env
  have r := hp.fst sm
  have c := hp.snd sm
  have g := time.unit.pull s env
  have u := (embed.pull s env).apply fld.size ((time.values.pull s env).apply sm r)
  have v := (embed.pull s env).apply fld.size c
  have ok := fld.localUnit (g := fun j => (a (s j)).g) sm.order g u v
  have hit := r.eq ((addr.apply small anchor).pull s env)
  have pin := v.eq (fld.add g (fld.inv g))
  refine (ok.truthAnd (hit.truthNot.truthOr pin)).congr (fun _ => rfl) ?_
  intro j
  simp only [TraceData.row, Set.mem_setOf_eq, TraceData.allows, Units.val_inv_eq_inv_val,
    imp_iff_not_or]

theorem TraceTime.bits (time : TraceTime x k z t a) (small : SizeTime x k) (field : FieldTime x z)
    (embed : MapTime x k z (fun i r => ι i r)) (rows : SizeTime x t)
    (addr : MapTime x t k y) :
    TestTime x (fun i => (t i).prod (k i)) (fun i p => (a i).read p.1 p.2 = true) := by
  refine TestTime.build _ (rows.prod small) ?_
  intro J B _ w s p env hp
  have fld := field.pull s env
  have sm := small.pull s env
  have r := (addr.pull s env).apply sm (hp.fst sm)
  have c := hp.snd sm
  have u := (embed.pull s env).apply fld.size ((time.values.pull s env).apply sm r)
  have v := (embed.pull s env).apply fld.size c
  simpa only [TraceData.read, TraceData.allows, truthBit_iff] using
    fld.nontrivialUnit (g := fun j => (a (s j)).g) sm.order (time.unit.pull s env)
      u v (time.char.pull s env)

#print axioms TraceTime.cells
#print axioms TraceTime.bits

end Andreev.Bit
