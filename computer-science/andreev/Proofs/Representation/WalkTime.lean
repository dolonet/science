import WordFoldRight
import TurnTime
import Trails

namespace Andreev.Bit

open Andreev.Word

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {K : I → Type} [∀ i, Field (K i)] {e : ∀ i, Numbering (K i)}
  {c : ∀ i, K i} {w : I → List Bool} {v z : ∀ i, Option (K i)}

theorem FieldTime.walkTime (field : FieldTime x e) (hc : ValueTime x e c)
    (hw : WordTime x w) (hv : ValueTime x (fun i => (e i).option) v) :
    ValueTime x (fun i => (e i).option) (fun i => walk (c i) (w i) (v i)) := by
  refine ValueTime.foldRight field.size.option hw (fun i l => walk (c i) l (v i)) hv ?_
  intro J B _ y s b l env bit acc
  exact (field.pull s env).step (hc.pull s env) bit acc

theorem mem_trail_iff {F : Type} [Field F] [DecidableEq F] (a : F) (u t : Option F)
    (l : List Bool) :
    t ∈ trail a u l ↔ ∃ j : Fin (l.length + 1), walk a (l.drop j.val) u = t := by
  induction l with
  | nil => simp [trail, walk, eq_comm]
  | cons b l ih =>
    rw [trail, Finset.mem_insert, ih]
    constructor
    · rintro (he | ⟨j,hj⟩)
      · exact ⟨0,he.symm⟩
      · exact ⟨j.succ,hj⟩
    · rintro ⟨j,hj⟩
      cases j using Fin.cases with
      | zero => exact Or.inl hj.symm
      | succ k => exact Or.inr ⟨k,hj⟩

theorem FieldTime.inTrail [∀ i, DecidableEq (K i)] (field : FieldTime x e)
    (hc : ValueTime x e c) (hw : WordTime x w)
    (hv : ValueTime x (fun i => (e i).option) v) (hz : ValueTime x (fun i => (e i).option) z) :
    WordTime x (fun i => [truthBit (z i ∈ trail (c i) (v i) (w i))]) := by
  have count : SizeTime x (fun i => Numbering.fin ((w i).length + 1)) :=
    (hw.trans (WordTime.length w)).add (WordTime.fixed x (marks 1))
  have test : TestTime x (fun i => Numbering.fin ((w i).length + 1))
      (fun i j => walk (c i) ((w i).drop j.val) (v i) = z i) := by
    refine TestTime.build _ count ?_
    intro J B _ y s j env pos
    have suffix := (env.trans (hw.reindex s)).drop (n := fun a => (j a).val) pos
    exact ((field.pull s env).walkTime (hc.pull s env) suffix (hv.pull s env)).eq (hz.pull s env)
  refine (test.any count).congr (fun _ => rfl) ?_
  intro i
  simp only [mem_trail_iff]

#print axioms FieldTime.walkTime
#print axioms mem_trail_iff
#print axioms FieldTime.inTrail

end Andreev.Bit
