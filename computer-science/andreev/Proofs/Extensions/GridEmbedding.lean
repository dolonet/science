import GridFixed
import FilterTime
import FieldArithmetic

namespace Andreev.Bit

open DG285.Plane

/-- Number the base field by the fixed points in the ambient field's numbering. -/
theorem FieldTime.gridEmbedding {I : Type*} {A : Type} [Fintype A] {x : I → List A}
    {F K : I → Type} [∀ i, Field (F i)] [∀ i, Fintype (F i)] [∀ i, Field (K i)]
    {z : ∀ i, Numbering (K i)} (h : FieldTime x z) (t : ∀ i, Tower (F i) (K i))
    (base : WordTime x (fun i => marks (Fintype.card (F i)))) :
    ∃ f : ∀ i, Numbering (F i), SizeTime x f ∧ MapTime x f z (fun i a => (t i).emb a) := by
  classical
  let fixed (i : I) (a : K i) := (t i).σ a = a
  have test : TestTime x z fixed := by
    refine TestTime.build _ h.size ?_
    intro J B _ y s a env arg
    refine (((h.pull s env).pow arg (env.trans (base.reindex s))).eq arg).congr
      (fun _ => rfl) ?_
    intro j
    dsimp only [fixed]
    rw [(t (s j)).pow]
  let embed (i : I) (a : F i) : {b // fixed i b} := ⟨(t i).emb a, (t i).fix a⟩
  let e (i : I) : F i ≃ {b // fixed i b} :=
    Equiv.ofBijective (embed i) ⟨
      fun _ _ he => (t i).emb.injective (congrArg Subtype.val he),
      fun b => by
        obtain ⟨a, ha⟩ := (Andreev.Lines.tower_fixed (t i) b.val).mp b.property
        exact ⟨a, Subtype.ext ha.symm⟩⟩
  let sub (i : I) := (z i).subtype (fixed i)
  let f (i : I) := Numbering.ofEquiv ((sub i).elem.trans (e i).symm)
  have size : SizeTime x f := test.sizeSubtype h.size
  refine ⟨f, size, MapTime.build _ size h.size ?_⟩
  intro J B _ y s a env arg
  have fixedArg : ValueTime y (fun j => sub (s j)) (fun j => e (s j) (a j)) :=
    arg.congr (fun _ => rfl) (fun _ => rfl)
  exact (test.pull s env).subtypeVal (h.size.pull s env) fixedArg

#print axioms Andreev.Bit.FieldTime.gridEmbedding

end Andreev.Bit
