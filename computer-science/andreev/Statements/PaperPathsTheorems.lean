import PaperPathsOutput
import PaperPathsLoad

namespace Andreev.Paper

open Andreev.Bit Andreev.Word DG285.Membership.FieldInput

namespace PathField

abbrev WordsAlphabet := Unit ⊕ Bool

abbrev RoutesAlphabet := WordsAlphabet ⊕ (Bool ⊕ Bool ⊕ Bool ⊕ Bool)

noncomputable def wordsOutput (i : PathField) (c : AdjoinRoot i.f)
    (w : AdjoinRoot i.f → List Bool) : List WordsAlphabet :=
  wordPair (marks (i.number.rank c).val) (wordsTape i.number w)

/-- The words, subset mask, two tables of word ranks, and complete route
blocks. The second word rank table is addressed by the reversed pair. -/
noncomputable def routesOutput (i : PathField) (c : AdjoinRoot i.f) (w : AdjoinRoot i.f → List Bool)
    (S : Finset (Option (AdjoinRoot i.f)))
    (f g : Option (AdjoinRoot i.f) × Option (AdjoinRoot i.f) → AdjoinRoot i.f) : List RoutesAlphabet :=
  let z := i.number.option
  let d := z.prod z
  wordPair (i.wordsOutput c w) (wordPair
    (List.ofFn (fun j => truthBit (z.elem j ∈ S)))
    (wordPair (numericTable (fun j => i.number.rank (f (d.elem j))))
      (wordPair (numericTable (fun j => i.number.rank (g (d.elem j))))
        (routesTape i.number (fun a b => directRoute c a b (w (f (a,b))) (w (g (b,a))))))))

theorem card_eq (i : PathField) :
    letI := residueFintype i.f i.monic
    Fintype.card (AdjoinRoot i.f) = i.q :=
  card_residue i.f i.monic

end PathField

private theorem pathFamily {I : Type*} (s : I → PathField) (hq : ∀ i, 2^20 ≤ (s i).q) :
    ∃ (t : ∀ i, ShortFamily (AdjoinRoot (s i).f) (s i).log),
      ValueTime (fun i => (s i).word) (fun i => (s i).number) (fun i => (t i).c) ∧
      WordsTime (fun i => (s i).word) (fun i => (s i).number) (fun i => (t i).w) := by
  letI : ∀ i, Fintype (AdjoinRoot (s i).f) := fun i => residueFintype (s i).f (s i).monic
  exact (PathField.fieldTime s).shortFamily (PathField.logTime s) (fun i => (s i).log_pos)
    (fun i => by rw [(s i).card_eq]; exact (s i).order_le_pow)
    (fun i => by rw [(s i).card_eq]; exact (s i).enough (hq i))

private theorem directFamily {K : Type} [Field K] [Fintype K] {L : ℕ} (t : ShortFamily K L) :
    Function.Injective (fun a => directWalk t.c (invertLetters (t.w a))) ∧
      maxWordLength (fun a => invertLetters (t.w a)) ≤ 68 * L := by
  refine ⟨?_, maxWordLength_le (fun a => ?_)⟩
  · simpa only [directWalk_invertLetters t.nz] using t.distinct
  · have h := (invertLetters_length (t.w a)).2
    have bound := Nat.mul_le_mul_left 2 (t.bound a)
    omega

/-- Lemma 3. A single machine emits q words in the A,D alphabet from the
field description. They act by q distinct maps of the projective line. -/
theorem lemma3 {I : Type*} (s : I → PathField) (hq : ∀ i, 2^20 ≤ (s i).q) :
    letI : ∀ i, Fintype (AdjoinRoot (s i).f) := fun i => residueFintype (s i).f (s i).monic
    ∃ (c : ∀ i, AdjoinRoot (s i).f) (w : ∀ i, AdjoinRoot (s i).f → List Bool),
      OrderTime (fun i => (s i).q) (fun i => (s i).word)
        (fun i => (s i).wordsOutput (c i) (w i)) ∧
      ∀ i, c i ≠ 0 ∧ c i ^ 6 ≠ 1 ∧ Function.Injective (fun a => directWalk (c i) (w i a)) ∧
        maxWordLength (w i) ≤ 68 * (s i).log := by
  letI : ∀ i, Fintype (AdjoinRoot (s i).f) := fun i => residueFintype (s i).f (s i).monic
  obtain ⟨t, hc, hw⟩ := pathFamily s hq
  let w (i : I) (a : AdjoinRoot (s i).f) := invertLetters ((t i).w a)
  have words : WordsTime (fun i => (s i).word) (fun i => (s i).number) w :=
    fun J _ _ _ pull a env rank => invertLettersTime (hw J pull a env rank)
  refine ⟨fun i => (t i).c, w, ?_, fun i => ⟨(t i).nz, (t i).sixth, directFamily (t i)⟩⟩
  exact (WordTime.pair hc (wordsTapeTime words (PathField.orderTime s))).orderTime 4
    (fun i => (s i).word_length)

/-- Lemma 4. In the same output as the distinct A,D words, the machine
writes the selected addresses and every route as an ordered list of visits.
Both estimates use the actual longest word in that output. -/
theorem lemma4 {I : Type*} (s : I → PathField) (hq : ∀ i, 2^20 ≤ (s i).q) :
    letI : ∀ i, Fintype (AdjoinRoot (s i).f) := fun i => residueFintype (s i).f (s i).monic
    letI : ∀ i, DecidableEq (AdjoinRoot (s i).f) := fun _ => Classical.decEq _
    ∃ (c : ∀ i, AdjoinRoot (s i).f) (w : ∀ i, AdjoinRoot (s i).f → List Bool)
      (S : ∀ i, Finset (Option (AdjoinRoot (s i).f)))
      (f g : ∀ i, Option (AdjoinRoot (s i).f) × Option (AdjoinRoot (s i).f) → AdjoinRoot (s i).f),
      let r := fun i a b => directRoute (c i) a b (w i (f i (a,b))) (w i (g i (b,a)))
      OrderTime (fun i => (s i).q) (fun i => (s i).word)
        (fun i => (s i).routesOutput (c i) (w i) (S i) (f i) (g i)) ∧
      ∀ i, c i ≠ 0 ∧ c i ^ 6 ≠ 1 ∧ Function.Injective (fun a => directWalk (c i) (w i a)) ∧
        maxWordLength (w i) ≤ 68 * (s i).log ∧ (S i).card = ((s i).q + 1 + 5) / 6 ∧
        (∀ a ∈ S i, ∀ b ∈ S i,
          directWalk (c i) (w i (f i (a,b))) a = directWalk (c i) (w i (g i (b,a))) b ∧
          (r i a b).head? = some a ∧ (r i a b).getLast? = some b ∧
          (r i a b).Chain' (DirectAdjacent (c i)) ∧ (r i a b).length - 1 ≤ 2 * maxWordLength (w i)) ∧
        (∀ z, ((S i ×ˢ S i).filter fun p => z ∈ r i p.1 p.2).card ≤
          24 * (s i).q * (maxWordLength (w i) + 1)) := by
  letI : ∀ i, Fintype (AdjoinRoot (s i).f) := fun i => residueFintype (s i).f (s i).monic
  letI : ∀ i, DecidableEq (AdjoinRoot (s i).f) := fun _ => Classical.decEq _
  obtain ⟨t, hc, hw⟩ := pathFamily s hq
  let field := PathField.fieldTime s
  let n := field.size.option
  have images := field.images hc hw
  obtain ⟨S,hs,hh⟩ := images.selectSix n (fun i => (t i).third)
  obtain ⟨m,hm,balanced⟩ := images.twelveTable n hs (fun i => (hh i).2)
  obtain ⟨f,hf,hit⟩ := field.walkIndex hc hw hs hm (fun i a ha b hb =>
    (Finset.mem_inter.mp ((balanced i).1 a ha b hb)).1)
  obtain ⟨g,hg,back⟩ := field.walkIndex hc hw hs (hm.swapDom n n n) (fun i b hb a ha =>
    (Finset.mem_inter.mp ((balanced i).1 a ha b hb)).2)
  let w (i : I) (a : AdjoinRoot (s i).f) := invertLetters ((t i).w a)
  have words : WordsTime (fun i => (s i).word) (fun i => (s i).number) w :=
    fun J _ _ _ pull a env rank => invertLettersTime (hw J pull a env rank)
  refine ⟨fun i => (t i).c, w, S, f, g, ?_, ?_⟩
  · have table := routesTapeTime field hc words hf hg
    exact (WordTime.pair (WordTime.pair hc (wordsTapeTime words field.size))
      (WordTime.pair hs (WordTime.pair hf (WordTime.pair hg table)))).orderTime 4
        (fun i => (s i).word_length)
  · intro i
    have eq (a : AdjoinRoot (s i).f) := directWalk_invertLetters (t i).nz ((t i).w a)
    have hcard : (S i).card = ((s i).q + 1 + 5) / 6 := by
      simpa only [Fintype.card_option, (s i).card_eq] using (hh i).1
    have load := directRoute_load (t i).nz (w i) (S i) (fun a b => m i (a,b))
      (by simpa only [w, eq, ShortFamily.images] using balanced i)
      (fun a b => f i (a,b)) (fun b a => g i (b,a))
      (by simpa only [w, eq] using hit i) (by simpa only [w, eq] using back i)
    refine ⟨(t i).nz, (t i).sixth, (directFamily (t i)).1, (directFamily (t i)).2, hcard, ?_, ?_⟩
    · intro a ha b hb
      have meet : directWalk (t i).c (w i (f i (a,b))) a = directWalk (t i).c (w i (g i (b,a))) b := by
        simpa only [w, eq] using (hit i a ha b hb).trans (back i b hb a ha).symm
      obtain ⟨start, finish, chain, _⟩ := directRoute_spec (t i).c a b _ _ meet
      refine ⟨meet, start, finish, chain, ?_⟩
      rw [directRoute_length]
      have hleft := length_le_max (w i) (f i (a,b))
      have hright := length_le_max (w i) (g i (b,a))
      omega
    · intro z
      simpa only [(s i).card_eq] using load z

end Andreev.Paper

#print axioms Andreev.Paper.PathField.card_eq
#print axioms Andreev.Paper.lemma3
#print axioms Andreev.Paper.lemma4
