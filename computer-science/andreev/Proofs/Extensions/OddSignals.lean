import RecordDigits
import JoinedDigits
import PrivateDigit
import OddBlockRead

namespace Andreev.OddPack

open Andreev.Bit

variable {F : Type} [Field F] {s d p : ℕ}

noncomputable def code (r : SiteRecord d) : F := ((recordEquiv d).symm r).val

noncomputable def bundle (r t : SiteRecord d) (u : Bool) : F :=
  joined (8 * packSlots d) ((recordEquiv d).symm r) ((recordEquiv d).symm t) u

noncomputable def assignment (x : Fin s → Bool) (z : Records d) : Place s d → F
  | .inl i => (x i).toNat
  | .inr a => code (z a)

theorem bundle_formula (r t : SiteRecord d) (u : Bool) :
    (bundle r t u : F) = code r + 2^(8 * packSlots d)*code t + 2^(16 * packSlots d)*u.toNat := by
  unfold bundle joined code
  rw [← Nat.mul_assoc 2 8]
  push_cast
  rfl

variable [CharP F p]

theorem code_inj (room : 2^(16 * packSlots d + 1) ≤ p) :
    Function.Injective (code (d := d) (F := F)) := by
  intro r t e
  have cap : 2^(8 * packSlots d) ≤ p :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 8 * packSlots d ≤ 16 * packSlots d + 1)).trans room
  apply (recordEquiv d).symm.injective
  apply Fin.ext
  exact below_cast (p := p) (lt_of_lt_of_le (Fin.isLt _) cap) (lt_of_lt_of_le (Fin.isLt _) cap) e

theorem bundle_inj (room : 2^(16 * packSlots d + 1) ≤ p)
    {r t r' t' : SiteRecord d} {u u' : Bool} (e : (bundle r t u : F) = bundle r' t' u') :
    r = r' ∧ t = t' ∧ u = u' := by
  have size (a b : SiteRecord d) (i : Bool) :
      joined (8 * packSlots d) ((recordEquiv d).symm a) ((recordEquiv d).symm b) i < p := by
    refine lt_of_lt_of_le (joined_lt _ _ _) ?_
    rw [← Nat.mul_assoc 2 8]
    exact room
  have h := below_cast (size r t u) (size r' t' u') e
  obtain ⟨x,y,z⟩ := joined_inj h
  exact ⟨(recordEquiv d).symm.injective x,(recordEquiv d).symm.injective y,z⟩

theorem Layout.reads_assignment [DecidableEq F] (g : Layout F p s d) (big : 2*s < 2^d)
    (x : Fin s → Bool) (z : Records d) (a : PackSite d) :
    g.reads (assignment x z) (.inr a) =
      bundle (z (a.next false)) (z (a.next true)) (privateInput x a) := by
  rw [g.reads_block, private_digit big x _ (fun _ => rfl), bundle_formula]
  rfl

#print axioms bundle_formula
#print axioms code_inj
#print axioms bundle_inj
#print axioms Layout.reads_assignment

end Andreev.OddPack
