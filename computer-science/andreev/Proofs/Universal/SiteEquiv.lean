import SiteRule
import PanelCorrect

namespace Andreev.Bit

open Andreev.Network

variable {s d n m : ℕ}

def PassRecords {s d : ℕ} (big : 2*s < 2^d) (p : Panel d)
    (t : (Fin s → Bool) × Records d) : Prop :=
  ∀ a, SiteRule big a (t.2 a) (observed t.2 t.1 p a)

private theorem passRecords_unique {big : 2*s < 2^d} {p : Panel d}
    {x : Fin s → Bool} {z w : Records d}
    (hz : PassRecords big p (x,z)) (hw : PassRecords big p (x,w)) : z = w :=
  ((siteRule_iff big z x p).mp hz).unique ((siteRule_iff big w x p).mp hw)

/-- The forward map reads the input. Its inverse restores the unique passing records. -/
theorem site_equiv (big : 2*s < 2^d) (p : Panel d) :
    ∃ e : {t // PassRecords big p t} ≃ {x // (p.program s).accepts big x},
      (∀ t, (e t).val = t.val.1) ∧ (∀ x, (e.symm x).val.1 = x.val) := by
  have records (x : {x // (p.program s).accepts big x}) :
      ∃ z, PassRecords big p (x.val,z) := by
    obtain ⟨z,hz⟩ := (valid_records (p.program s) big x.val).mp x.property
    exact ⟨z,(siteRule_iff big z x.val p).mpr hz⟩
  let e : {t // PassRecords big p t} ≃ {x // (p.program s).accepts big x} :=
    { toFun := fun t => ⟨t.val.1, (valid_records (p.program s) big t.val.1).mpr
          ⟨t.val.2,(siteRule_iff big t.val.2 t.val.1 p).mp t.property⟩⟩
      invFun := fun x => ⟨(x.val,Classical.choose (records x)),Classical.choose_spec (records x)⟩
      left_inv := fun t => Subtype.ext (Prod.ext rfl
        (passRecords_unique (Classical.choose_spec (records _)) t.property))
      right_inv := fun _ => Subtype.ext rfl }
  exact ⟨e,fun _ => rfl,fun _ => rfl⟩

theorem site_compiled (C : RawCircuit n m) (hm : m ≤ s) (hn : n ≤ s)
    (big : 2*s < 2^d) (x : Fin s → Bool) :
    (∃! z, PassRecords big (writePanel (compileBits d C hm)) (x,z)) ↔
      C.accepted (fun a => x (Fin.castLE hn a)) ∧ ∀ a : Fin s, n ≤ a.val → x a = false := by
  rw [← compiled_records C hm hn big x]
  constructor
  · rintro ⟨z,hz,_⟩
    exact ⟨z,(siteRule_iff big z x _).mp hz⟩
  · rintro ⟨z,hz⟩
    have pass := (siteRule_iff big z x _).mpr hz
    exact ⟨z,pass,fun _ hw => passRecords_unique hw pass⟩

#print axioms Andreev.Bit.site_equiv
#print axioms Andreev.Bit.site_compiled

end Andreev.Bit
