import TreeProof
import TreeClock
import KeepCopy

namespace Andreev.Bit

open Andreev.Network Andreev.Routing

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {V E D K : I → Type} [∀ i, Fintype (V i)] [∀ i, Fintype (E i)] [∀ i, Fintype (K i)]
  [∀ i, Field (K i)] [∀ i, DecidableEq (K i)] [∀ i, DecidableEq (V i)]
  {v : ∀ i, Numbering (V i)} {e : ∀ i, Numbering (E i)} {d : ∀ i, Numbering (D i)}
  {z : ∀ i, Numbering (K i)} {H : ∀ i, Graph (V i) (E i) (D i)}
  {c : ∀ i, K i} {B : I → ℕ}
  {R : ∀ i, V i → Finset (Option (K i))} {M : ∀ i, E i → Finset (Option (K i))}

theorem FieldTime.forest (field : FieldTime x z) (hc : ValueTime x z c)
    (nz : ∀ i, c i ≠ 0) (size : SizeTime x v)
    (hr : TestTime x (fun i => (v i).prod (z i).option) (fun i p => p.2 ∈ R i p.1))
    (ok : ∀ i, Regions LEnd (REnd (c i)) (R i)) :
    ∃ U : ∀ i, V i → Finset (Option (K i)),
      TestTime x (fun i => (v i).prod (z i).option) (fun i p => p.2 ∈ U i p.1) ∧
      ∀ i, Regions LEnd (REnd (c i)) (U i) ∧
        ∀ w, U i w ⊆ R i w ∧ CutTree LEnd (REnd (c i)) (U i w) ∧
          ∀ a, AtVertex LEnd (REnd (c i)) (U i w) a ↔ AtVertex LEnd (REnd (c i)) (R i w) a := by
  obtain ⟨b,hb,hit⟩ := TestTime.firstMap (p := fun i w a => a ∈ R i w)
    hr size field.size.option (fun i w => ((ok i).1 w).1)
  let U (i : I) (w : V i) := plant (z i).option LEnd (REnd (c i)) (R i w) (b i w)
    (Fintype.card (Option (K i)))
  have spec (i : I) (w : V i) := plant_correct (z i).option LEnd (REnd (c i)) (R i w)
    (b i w) (hit i w) (fun _ => by simp [LEnd, REnd]) ((ok i).1 w).2
  refine ⟨U,?_,?_⟩
  · refine TestTime.build _ (size.prod field.size.option) ?_
    intro J B _ y s p env hp
    have fld := field.pull s env
    have so := fld.size.option
    have w := hp.fst so
    have row : TestTime y (fun j => (z (s j)).option) (fun j a => a ∈ R (s j) (p j).1) := by
      refine TestTime.build _ so ?_
      intro L C _ r u a old ha
      exact ((hr.pull s env).pull u old).apply ((w.pull u old).pair ha (so.pull u old))
    exact (fld.plantTime (hc.pull s env) (fun j => nz (s j)) row
      ((hb.pull s env).apply so w)).apply (hp.snd so)
  · intro i
    refine ⟨⟨fun w => ⟨(spec i w).2.1,(spec i w).2.2.1.1⟩,?_⟩,
      fun w => ⟨(spec i w).1,(spec i w).2.2⟩⟩
    rintro u w ⟨a,hu,hw⟩
    exact (ok i).2 u w ⟨a,((spec i u).2.2.2 a).mp hu,((spec i w).2.2.2 a).mp hw⟩

#print axioms FieldTime.forest

end Andreev.Bit
