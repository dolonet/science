import OddRules
import DataLabel

namespace Andreev.OddPack

open DG29.TraceControls Andreev.Bit Andreev.Two

variable {F K Y : Type} [Field F] [Field K] [Algebra F K] [DecidableEq K]
  {s d n : ℕ} {T : Finset K}
  (S : RowSystem F K (Place s d) Y (Fin s) (PackSite d) T)

/-- The retained address of an original input coordinate. -/
def dataAddress (hn : n ≤ s) : Fin n ↪ K where
  toFun i := S.siteAddress (.inl (Fin.castLE hn i))
  inj' i j h := by
    have eq : Fin.castLE hn i = Fin.castLE hn j :=
      Sum.inl.inj (Sum.inl.inj (S.address.injective (Subtype.ext h)))
    exact Fin.ext (congrArg (fun k : Fin s => k.val) eq)

/-- The padded symbol for an input bit. -/
noncomputable def label (hn : n ≤ s) (Z : Finset K) (i : Fin n) : Bool → K :=
  dataSymbol S (Equiv.refl K) (.inl (Fin.castLE hn i)) (fun b => (b.toNat : F)) Z

theorem label_spec (hn : n ≤ s) (big : 2*s < 2^d) (w : Panel d)
    (Z : Finset K) (hd : Disjoint T Z) (i : Fin n) :
    let a : Place s d := .inl (Fin.castLE hn i)
    let L := Andreev.paddedRow T Z (localLists S id (checkLocal big w))
    Function.Injective (label S hn Z i) ∧
    (∀ y, y ∈ L (dataAddress S hn i) ↔ ∃ b, y = label S hn Z i b) ∧
    ∀ y, y ∈ L (dataAddress S hn i) →
      y = label S hn Z i
        (truthBit ((S.readings a (y / (Andreev.rootProduct Z).eval (S.siteAddress a))).1 = 1)) := by
  dsimp only
  let a : Place s d := .inl (Fin.castLE hn i)
  let v : Bool → F := fun b => (b.toNat : F)
  let rule : Place s d → F → F → Prop := checkLocal big w
  have vinj : Function.Injective v := by
    intro b c h
    cases b <;> cases c <;> simp_all [v, Bool.toNat]
  have ha : S.siteAddress a ∈ T := (S.address (.inl a)).property
  obtain ⟨inj, mem, dec⟩ := data_symbols S (Equiv.refl K) rule a v vinj
    (fun _ _ => Iff.rfl) T Z hd ha (localLists S id rule) (fun _ => Iff.rfl)
  refine ⟨inj, mem, ?_⟩
  intro y hy
  obtain ⟨b, h⟩ := (mem y).mp hy
  have read := (dec y b).mp h
  change S.readings a (y / (Andreev.rootProduct Z).eval (S.siteAddress a)) = (v b, 0) at read
  change y = label S hn Z i
    (truthBit ((S.readings a (y / (Andreev.rootProduct Z).eval (S.siteAddress a))).1 = 1))
  rw [read]
  have digit : truthBit (v b = 1) = b := by
    apply Bool.eq_iff_iff.mpr
    rw [truthBit_iff]
    cases b <;> simp [v, Bool.toNat]
  rw [digit]
  exact h

end Andreev.OddPack

#print axioms Andreev.OddPack.dataAddress
#print axioms Andreev.OddPack.label
#print axioms Andreev.OddPack.label_spec
