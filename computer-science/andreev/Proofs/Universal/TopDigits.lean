import WritePanel
import LaneSiteTime
import SlotTime
import TableCost
import SearchNumber
import TruthTime

namespace Andreev.Bit

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A} {s d : I → ℕ}

theorem LayoutTime.rootSite (layout : LayoutTime x s d) {r : ∀ i, Fin (2^d i)}
    (arg : ValueTime x (fun i => Numbering.fin (2^d i)) r) :
    ValueTime x (fun i => siteNumber (d i))
      (fun i => Andreev.Bit.rootSite (d i) (r i).val) := by
  have coord := layout.depth.reverseBlock arg layout.blocks
  refine ValueTime.pair
    (e := fun i => Numbering.fin (2^d i)) (f := fun _ => Numbering.fin 64)
    (a := fun i => (Andreev.Bit.rootSite (d i) (r i).val).1)
    (b := fun i => (Andreev.Bit.rootSite (d i) (r i).val).2)
    ?_ (WordTime.fixed x (marks 0)) (WordTime.fixed x (marks 64))
  simpa [ValueTime, Numbering.rank, Numbering.fin, Andreev.Bit.rootSite, blockWord] using coord

private theorem topDigitTime (layout : LayoutTime x s d) {σ : ∀ i, Setting (s i) (d i)}
    (setting : TestTime x (fun i => programNumber (s i) (d i))
      (fun i j => σ i (slot (s i) (d i) j) = true))
    {r : ∀ i, Fin (2^d i)} (arg : ValueTime x (fun i => Numbering.fin (2^d i)) r)
    (a b : Bool) : WordTime x (fun i => [truthBit (topDigit (σ i) (r i) a b = true)]) := by
  have pos : WordTime x (fun i => marks (r i).val) := arg
  refine (pos.lt layout.bound).ofDecide.truthCases ?_ ?_
  · let f := fun i : {i // (r i).val < s i} => i.val
    let input (i : {i // (r i).val < s i}) : Fin (s (f i)) := ⟨(r (f i)).val, i.property⟩
    have idx : ValueTime (fun i => x (f i)) (fun i => Numbering.fin (s (f i))) input :=
      pos.reindex f
    by_cases active : a = false ∧ b = false
    · refine ((setting.pull f (WordTime.self _)).apply ((layout.reindex f).pad idx)).congr
        (fun _ => rfl) ?_
      intro i
      rw [topDigit, dif_pos i.property, if_pos active]
    · refine (WordTime.fixed _ [truthBit (false = true)]).congr (fun _ => rfl) ?_
      intro i
      rw [topDigit, dif_pos i.property, if_neg active]
  · let f := fun i : {i // ¬(r i).val < s i} => i.val
    refine ((setting.pull f (WordTime.self _)).apply
      ((layout.reindex f).op (arg.pull f (WordTime.self _)) a b)).congr (fun _ => rfl) ?_
    intro i
    rw [topDigit, dif_neg i.property]

theorem LayoutTime.topDigits (layout : LayoutTime x s d) {σ : ∀ i, Setting (s i) (d i)}
    (setting : TestTime x (fun i => programNumber (s i) (d i))
      (fun i j => σ i (slot (s i) (d i) j) = true)) (a b : Bool) :
    TestTime x (fun i => siteNumber (d i))
      (fun i p => writePanel (σ i) p (.inr (.inr (.inr (a,b)))) = true) := by
  have blocks : SizeTime x (fun i => Numbering.fin (2^d i)) := layout.blocks
  have residues : SizeTime x (fun _ => Numbering.fin 64) := WordTime.fixed x (marks 64)
  refine TestTime.build _ (blocks.prod residues) ?_
  intro J B _ y f p env site
  let pred (j : J) (r : Fin (2^d (f j))) :=
    Andreev.Bit.rootSite (d (f j)) r.val = p j ∧ topDigit (σ (f j)) r a b = true
  have count := blocks.pull f env
  have tests : TestTime y (fun j => Numbering.fin (2^d (f j))) pred := by
    refine TestTime.build pred count ?_
    intro K C _ z g r pull arg
    have localLayout := (layout.pull f env).pull g pull
    have localSetting := (setting.pull f env).pull g pull
    exact ((localLayout.rootSite arg).eq (site.pull g pull)).truthAnd
      (topDigitTime localLayout localSetting arg a b)
  refine (tests.any count).congr (fun _ => rfl) ?_
  intro j
  simp [writePanel, pred]

#print axioms Andreev.Bit.LayoutTime.rootSite
#print axioms Andreev.Bit.LayoutTime.topDigits

end Andreev.Bit
