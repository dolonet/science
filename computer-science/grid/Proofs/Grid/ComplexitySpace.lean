import Grid.ComplexityMachine

/-!
# Appendix A. Packed registers for the traversals and scans

An occupied slot holds a screen word. Finite lists are represented by
their lengths and the occupied prefixes of fixed arrays. The representation
lemmas concern the mathematical registers. Heap usage of the Lean checker
is a separate quantity.
-/
namespace Grid.Recognition.DFS
open Finset
variable {G : Type} [AddCommGroup G] [DecidableEq G]
variable {X E : Finset G} {f L : Finset (Finset G)}

def Stored (X : Finset G) (b : Buffer G) :=
  Capacity X.card b ∧ ∀ E ∈ b.hits, E ⊆ X

theorem stored_step (hf : ∀ F ∈ f, F ⊆ X)
    (E S : Finset G) {b c : Buffer G} (h : Stored X b)
    (e : record X.card f E S b = some c) : Stored X c := by
  refine ⟨record_capacity _ _ _ _ h.1 e,?_⟩
  unfold record at e
  split_ifs at e
  · rename_i he _
    cases Option.some.inj e
    intro F hF
    rcases List.mem_cons.mp hF with rfl|hF
    · exact hf _ he
    · exact h.2 F hF
  · cases Option.some.inj e
    exact h.2

theorem stored_prefix (hf : ∀ F ∈ f, F ⊆ X)
    (xs : List (Finset G × Finset G)) {c : Buffer G}
    (h : feed (record X.card f) xs ⟨[],0⟩ = some c) :
    Stored X c :=
  feed_preserves (b := ⟨[],0⟩) (Stored X) _ (fun E S _ _ => stored_step hf E S) xs
    ⟨⟨rfl,Nat.zero_le _⟩,by simp⟩ h

def wordList (X : Finset G) (l : List (Finset G)) := l.map (pack X)

theorem wordList_injective {l m : List (Finset G)}
    (hl : ∀ E ∈ l, E ⊆ X) (hm : ∀ E ∈ m, E ⊆ X)
    (he : wordList X l = wordList X m) : l = m := by
  induction l generalizing m with
  | nil => cases m <;> simp_all [wordList]
  | cons E es ih =>
    cases m with
    | nil => simp [wordList] at he
    | cons F fs =>
      simp only [wordList,List.map_cons,List.cons.injEq] at he
      have hh := pack_eq (hl _ (List.mem_cons_self ..)) (hm _ (List.mem_cons_self ..)) he.1
      rw [hh,ih (fun _ h => hl _ (List.mem_cons_of_mem _ h))
        (fun _ h => hm _ (List.mem_cons_of_mem _ h)) he.2]

theorem stored_words {b : Buffer G} (h : Stored X b) :
    (wordList X b.hits).length ≤ X.card := by
  rw [wordList,List.length_map,← h.1.1]
  exact h.1.2

/-- A traversal stack has five words per frame. The two tables of masks
give the false and true branches. Two buffers of n hits have one counter
each. A further array holds a cell order. Three words hold a normalized
description, and one word per retained dimension holds its length. -/
abbrev Slots (n a : ℕ) :=
  (Fin (n+1) × Fin 5) ⊕ (Fin n × Bool) ⊕ (Bool × Fin n) ⊕ Bool ⊕ Fin n ⊕ Fin 3 ⊕ Fin a

theorem slots_exact (n a : ℕ) : Fintype.card (Slots n a) = 10*n + a + 10 := by
  simp [Slots,Fintype.card_sum,Fintype.card_prod]
  omega

theorem slots_linear (n a : ℕ) (ha : 2^a ≤ n) :
    Fintype.card (Slots n a) ≤ 11*n + 10 := by
  rw [slots_exact]
  have := n_le_two_pow a
  omega

theorem bits_linear (n a : ℕ) (ha : 2^a ≤ n) :
    Fintype.card (Slots n a) * n ≤ (11*n + 10)*n :=
  Nat.mul_le_mul_right _ (slots_linear n a ha)

/- Coordinate lengths of the retained axes are themselves bounded by n. -/
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℤ}
variable {A B T : Finset (ι → ℤ)}

theorem axis_fits (hx : (screen n).Nonempty) (i : ι) :
    (n i).toNat ≤ (screen n).card := by
  have ht := (rect_ends hx).1
  let embed (j : ℕ) : ι → ℤ := fun a => if a = i then j+1 else 1
  have hi : Function.Injective embed := by
    intro a b he
    simpa [embed] using congrFun he i
  have hs : (range (n i).toNat).image embed ⊆ screen n := by
    intro v hv
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
    apply mem_screen.mpr
    intro a
    by_cases h : a = i
    · subst a
      rw [mem_range,Int.lt_toNat] at hj
      simp only [embed,if_pos rfl]
      omega
    · have h' := (mem_screen.mp ht a).2
      simpa [embed,h] using h'
  simpa [card_image_of_injective _ hi] using card_le_card hs

def descriptor (n : ι → ℤ) (A B T : Finset (ι → ℤ)) :=
  (pack (screen n) (shift A 1),pack (screen n) (shift B 1),pack (screen n) T)

theorem description_words {P Q R : Finset (ι → ℤ)}
    (h : Valid (screen n) A B T) (hn : (axes ι).loc (A ∪ B) = 0)
    (h' : Valid (screen n) P Q R) (hn' : (axes ι).loc (P ∪ Q) = 0)
    (eq : descriptor n A B T = descriptor n P Q R) :
    (A,B,T) = (P,Q,R) := by
  obtain ⟨ht,hd⟩ := Recognition.addresses h hn
  obtain ⟨hr,he⟩ := Recognition.addresses h' hn'
  rw [shift_union,union_subset_iff] at hd he
  simp only [descriptor,Prod.mk.injEq] at eq
  have ha := congrArg (fun U => shift U (-1)) (pack_eq hd.1 he.1 eq.1)
  have hb := congrArg (fun U => shift U (-1)) (pack_eq hd.2 he.2 eq.2.1)
  simp only [shift_shift,add_neg_self,shift_zero] at ha hb
  rw [ha,hb,pack_eq ht hr eq.2.2]

theorem screen_registers (hx : (screen n).Nonempty) (h : Valid (screen n) A B T)
    (hn : (axes ι).loc (A ∪ B) = 0) :
    Fintype.card (Slots (screen n).card (univ.filter (fun i => 2 ≤ n i)).card) ≤
        11*(screen n).card+10 ∧
    safe (screen n) A B T (screen n).toList ∅ T ∧
    (visit (screen n) A B T none).peak ≤ (screen n).card+1 ∧
    ∀ k, (visit (screen n) ∅ ∅ ∅ (some k)).peak ≤ (screen n).card+1 := by
  have ht := (Recognition.addresses h hn).1
  have hp := packed_visit A B ht none
  exact ⟨slots_linear _ _ (omitted_axes hx),hp.1,hp.2,fun k =>
    (packed_visit ∅ ∅ (empty_subset _) (some k)).2⟩

end Grid.Recognition.DFS

