import RoutePredicate
import SafeRoutes
import Sample
import FilterTime

namespace Andreev.Bit

open scoped Finset

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}

/-- Use the source rank as the rank of the selected symbol and its slot. -/
theorem TestTime.sampleTime {K V : I → Type} [∀ i, Fintype (K i)] [∀ i, Fintype (V i)]
    [∀ i, DecidableEq (V i)] [∀ i, DecidableEq (K i)]
    {e : ∀ i, Numbering (K i)} {v : ∀ i, Numbering (V i)} {S : ∀ i, Finset (V i)}
    (hs : TestTime x v (fun i a => a ∈ S i)) (n : SizeTime x e) (l : SizeTime x v)
    (h : ∀ i, Fintype.card (K i) ≤ 8 * (S i).card) :
    ∃ g : ∀ i, K i → V i, MapTime x e v g ∧
      ∀ i, (∀ a, g i a ∈ S i) ∧ ∀ (P : V i × V i → Prop) [DecidablePred P],
        (Finset.univ.filter fun p : K i × K i => P (g i p.1, g i p.2)).card ≤
          64 * (((S i) ×ˢ (S i)).filter P).card := by
  let selected (i : I) := (v i).subtype (fun a => a ∈ S i)
  let slots (i : I) := (selected i).prod (Numbering.fin 8)
  have capacity (i : I) : (e i).size ≤ (slots i).size := by
    rw [Numbering.size_card, Numbering.size_card]
    simpa [slots, Fintype.card_prod, Nat.mul_comm] using h i
  let index (i : I) : K i ↪ (↥(S i) × Fin 8) :=
    (e i).elem.symm.toEmbedding.trans ((Fin.castLEEmb (capacity i)).trans
      (slots i).elem.toEmbedding)
  let g (i : I) (a : K i) := (index i a).1.val
  refine ⟨g, ?_, fun i => ⟨fun a => (index i a).1.property, ?_⟩⟩
  · refine MapTime.build g n l ?_
    intro J B _ y s a env arg
    have indexed : ValueTime y (fun j => slots (s j)) (fun j => index (s j) (a j)) := by
      refine arg.congr (fun _ => rfl) ?_
      intro j
      simp [ValueTime, index, Numbering.rank]
    have width : SizeTime y (fun _ => Numbering.fin 8) := WordTime.fixed y (marks 8)
    exact (hs.pull s env).subtypeVal (l.pull s env) (indexed.fst width)
  · intro P _
    exact Andreev.Routing.sample_of_embedding (S i) (index i) P

#print axioms TestTime.sampleTime

end Andreev.Bit
