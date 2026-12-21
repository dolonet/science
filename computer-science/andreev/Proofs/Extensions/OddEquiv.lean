import OddCompiled
import OddAdmissible
import OddDecode

namespace Andreev.OddPack

open Andreev.Bit Andreev.Network

variable {F : Type} [Field F] {s d p n m : ℕ} [CharP F p] [DecidableEq F]

noncomputable def initial (w : Panel d) (x : Fin s → Bool) : Place s d → F :=
  assignment x (runRecords w x)

theorem Layout.admissible_iff (g : Layout F p s d) (big : 2*s < 2^d)
    (w : Panel d) (f : Place s d → F) :
    g.accepts big w f ↔ ∃ x, (w.program s).accepts big x ∧ f = initial w x := by
  constructor
  · intro h
    obtain ⟨x,z,rfl⟩ := g.decoded big w f h
    obtain ⟨rfl,hx⟩ := (pass_iff_run big w x z).mp ((g.assignment_iff big w x z).mp h)
    exact ⟨x,hx,rfl⟩
  · rintro ⟨x,hx,rfl⟩
    exact (g.assignment_iff big w _ _).mpr ((pass_iff_run big w x _).mpr ⟨rfl,hx⟩)

theorem Layout.compiled (g : Layout F p s d) (big : 2*s < 2^d)
    (C : RawCircuit n m) (hm : m ≤ s) (hn : n ≤ s) :
    let w := writePanel (compileBits d C hm)
    ∃ e : {f // g.accepts big w f} ≃ {x // C.accepted x},
      ∀ x, (e.symm x).val = initial w (extend s x.val) := by
  intro w
  obtain ⟨e,_,he⟩ := compiled_inputs C hm hn big
  let f (x : {x // (w.program s).accepts big x}) : {f // g.accepts big w f} :=
    ⟨initial w x.val,(g.admissible_iff big w _).mpr ⟨x.val,x.property,rfl⟩⟩
  have inj : Function.Injective f := by
    intro x y h
    have eq : (initial w x.val : Place s d → F) = initial w y.val := congrArg Subtype.val h
    exact Subtype.ext (assignment_inj g.digits eq).1
  have sur : Function.Surjective f := by
    intro a
    obtain ⟨x,hx,h⟩ := (g.admissible_iff big w _).mp a.property
    exact ⟨⟨x,hx⟩,Subtype.ext h.symm⟩
  refine ⟨(Equiv.ofBijective f ⟨inj,sur⟩).symm.trans e,?_⟩
  intro x
  change initial w (e.symm x).val = _
  rw [he]

#print axioms Layout.admissible_iff
#print axioms Layout.compiled

end Andreev.OddPack
