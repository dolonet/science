import CandidateCode
import DistinctTime
import ShortWords

namespace Andreev.Bit

open Andreev.Word

variable {F : Type} [Field F]

noncomputable def actionCode (e : Numbering F) (L : ℕ) (c : F) (z : F × Fin (10*L)) :=
  walk c (candidateCode e L z)

def freshCode (e : Numbering F) (L : ℕ) (c : F) :=
  (candidateNum e L).novel (actionCode e L c)

def enoughCodes (e : Numbering F) (L : ℕ) (c : F) : Prop :=
  (c ≠ 0 ∧ c^6 ≠ 1) ∧ e.size ≤ ((candidateNum e L).subtype (freshCode e L c)).size

theorem exists_enoughCodes [Fintype F] (e : Numbering F) {L : ℕ} (hl : 1 ≤ L)
    (hlen : Fintype.card F ≤ 2^L) (hq : 2 + 4*(10*L)^2 ≤ Fintype.card F) :
    ∃ c, enoughCodes e L c := by
  have fit (i : F) : (e.rank i).val < 2^L :=
    (e.rank i).isLt.trans_le (e.size_card.le.trans hlen)
  let w : F ↪ List Bool := ⟨fun i => widthBits (e.rank i).val L,
    fun i j h => e.elem.symm.injective (Fin.ext (widthBits_inj (fit i) (fit j) h))⟩
  obtain ⟨c,hc,hs,pick,hp⟩ := candidate_words w hl (fun i => widthBits_length _ _) hq
  exact ⟨c,⟨hc,hs⟩,e.size_card.le.trans
    ((candidateNum e L).novel_size (actionCode e L c) pick hp)⟩

universe u

variable {I : Type u} {A : Type} [Fintype A] {x : I → List A}
  {K : I → Type} [∀ i, Field (K i)] {e : ∀ i, Numbering (K i)}
  {L : I → ℕ} {c : ∀ i, K i}

theorem FieldTime.freshCodes (field : FieldTime x e) (hl : WordTime x (fun i => marks (L i)))
    (hc : ValueTime x e c) :
    TestTime x (fun i => candidateNum (e i) (L i))
      (fun i => freshCode (e i) (L i) (c i)) := by
  have sz := hl.candidateSize field.size
  refine TestTime.novel sz (a := fun i => actionCode (e i) (L i) (c i)) ?_
  refine TestTime.build _ (sz.prod sz) ?_
  intro J B _ y s z env arg
  have words := hl.candidateWords e
  have w := words J s (fun j => (z j).1) env (arg.fst (sz.pull s env))
  have v := words J s (fun j => (z j).2) env (arg.snd (sz.pull s env))
  let a := fun j => actionCode (e (s j)) (L (s j)) (c (s j)) (z j).1
  let b := fun j => actionCode (e (s j)) (L (s j)) (c (s j)) (z j).2
  have size := (field.size.pull s env).option
  have test : TestTime y (fun j => (e (s j)).option) (fun j t => a j t = b j t) := by
    refine TestTime.build _ size ?_
    intro T D _ u r t old ht
    have f := (field.pull s env).pull r old
    have p := (hc.pull s env).pull r old
    exact (f.walkTime p (old.trans (w.reindex r)) ht).eq
      (f.walkTime p (old.trans (v.reindex r)) ht)
  refine (test.all size).congr (fun _ => rfl) ?_
  intro j
  exact congrArg (fun p => [truthBit p]) (propext (show (∀ t, a j t = b j t) ↔ a j = b j
    from ⟨fun h => funext h, fun h => congrFun h⟩))

theorem FieldTime.enoughCodesTest (field : FieldTime x e)
    (hl : WordTime x (fun i => marks (L i))) :
    TestTime x e (fun i => enoughCodes (e i) (L i)) := by
  refine TestTime.build _ field.size ?_
  intro J B _ y s c env hc
  have f := field.pull s env
  have l := env.trans (hl.reindex s)
  have size := (f.freshCodes l hc).sizeSubtype (l.candidateSize f.size)
  have nz := (hc.eq f.zero).truthNot
  have ne := ((f.pow hc (WordTime.fixed y (marks 6))).eq f.one).truthNot
  exact (nz.truthAnd ne).truthAnd (WordTime.le f.size size).ofDecide

#print axioms actionCode
#print axioms freshCode
#print axioms enoughCodes
#print axioms exists_enoughCodes
#print axioms FieldTime.freshCodes
#print axioms FieldTime.enoughCodesTest

end Andreev.Bit
