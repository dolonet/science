import WordChoice
import Prefixes
import FixedPoints

namespace Andreev.Word

open Finset
open scoped Classical
noncomputable section

variable {K : Type} [Field K] [Fintype K]

private theorem strings (K : Type) [Fintype K] {L : ℕ} (h : Fintype.card K ≤ 2^L) :
    ∃ w : K ↪ List Bool, ∀ i, (w i).length = L := by
  obtain ⟨e⟩ : Nonempty (K ↪ (Fin L → Bool)) :=
    Function.Embedding.nonempty_of_card_le (by simpa [Fintype.card_fun] using h)
  exact ⟨e.trans ⟨List.ofFn, List.ofFn_injective⟩, fun _ => List.length_ofFn _⟩

/-- Select distinct transformations from the encoded words followed by repeated blocks. -/
theorem candidate_words {L : ℕ} (w : K ↪ List Bool) (hl : 1 ≤ L)
    (hw : ∀ i, (w i).length = L) (hq : 2 + 4*(10*L)^2 ≤ Fintype.card K) :
    ∃ c : K, c ≠ 0 ∧ c^6 ≠ 1 ∧ ∃ pick : K → K × Fin (10*L),
      Function.Injective (fun i => walk c
        (encode (w (pick i).1) ++ repeatedBlock (pick i).2.val)) := by
  obtain ⟨u, hu, hp, hn⟩ := enough_images w L hl hw hq
  let f (i : K) := point (bits u (w i))
  let S := univ.image f
  have pick (z : ↥S) : ∃ i, f i = z.val := by
    obtain ⟨i, _, hi⟩ := mem_image.mp z.property
    exact ⟨i, hi⟩
  choose r hr using pick
  obtain ⟨e⟩ : Nonempty (K ↪ (Fin (10*L) × ↥S)) :=
    Function.Embedding.nonempty_of_card_le (by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]
      exact hn)
  have hc := inv_ne_zero hu
  refine ⟨u⁻¹, hc, ?_, fun i => (r (e i).2, (e i).1), ?_⟩
  · intro h
    apply hp 3 (by decide) (by omega)
    rw [inv_pow, inv_eq_one] at h
    exact h
  · intro i j h
    have first (k : K) :
        walk u⁻¹ (encode (w (r (e k).2)) ++ repeatedBlock (e k).1.val) (some 0) =
          (e k).2.val := by
      rw [walk_append, repeatedBlock_fixes_zero hu, walk_encode hu]
      exact hr _
    have hz := congrFun h (some 0)
    dsimp only at hz
    rw [first, first] at hz
    have h₂ : (e i).2 = (e j).2 := Subtype.ext hz
    apply e.injective
    refine Prod.ext (repeatedBlock_injective hu hp ?_) h₂
    funext x
    have hx := congrFun h x
    dsimp only at hx
    rw [walk_append, walk_append, h₂] at hx
    exact (walk_bijective hc _).injective hx

/-- Choose a short transformation for each field element. The index is
only an enumeration. Its name need not be the image of zero. -/
theorem short_words (K : Type) [Field K] [Fintype K] {L : ℕ} (hl : 1 ≤ L)
    (hlen : Fintype.card K ≤ 2^L) (hq : 2 + 4*(10*L)^2 ≤ Fintype.card K) :
    ∃ c : K, c ≠ 0 ∧ c^6 ≠ 1 ∧ ∃ w : K → List Bool,
      (∀ i, (w i).length ≤ 34*L) ∧ Function.Injective (fun i => walk c (w i)) := by
  obtain ⟨w, hw⟩ := strings K hlen
  obtain ⟨c, hc, hc6, pick, hinj⟩ := candidate_words w hl hw hq
  refine ⟨c, hc, hc6, fun i => encode (w (pick i).1) ++ repeatedBlock (pick i).2.val,
    ?_, hinj⟩
  intro i
  rw [List.length_append, repeatedBlock_length]
  have hlen' := encode_length (w (pick i).1)
  rw [hw] at hlen'
  have h := (pick i).2.isLt
  omega

#print axioms candidate_words
#print axioms short_words

end
end Andreev.Word
