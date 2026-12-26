import Grid.ComplexityReadOnce

/-!
# Appendix A. Word representation of traversal frames

A screen word is a bit at each cell. The two set-valued registers are
the current image prefix and the surviving placements. The counters
store the number of unassigned cells and the prefix weight. A branch bit
distinguishes the two return points of a depth-first call.
-/
namespace Grid.Recognition.DFS
open Finset
variable {G : Type} [AddCommGroup G] [DecidableEq G]
variable {X A B T E S : Finset G} {i : G} {l : List G}

abbrev Word (X : Finset G) := ↥X → Bool

def pack (X E : Finset G) : Word X := fun i => decide (i.val ∈ E)

theorem pack_card (X : Finset G) : Fintype.card (Word X) = 2^X.card := by
  simp [Word,Fintype.card_fun]

theorem pack_eq (he : E ⊆ X) (hs : S ⊆ X) (h : pack X E = pack X S) : E = S := by
  ext j
  by_cases hj : j ∈ X
  · simpa [pack] using congrFun h ⟨j,hj⟩
  · exact iff_of_false (fun h => hj (he h)) (fun h => hj (hs h))

def wordAnd (x y : Word X) : Word X := fun j => x j && y j
def wordOr (x y : Word X) : Word X := fun j => x j || y j

theorem and_pack (X E S : Finset G) :
    pack X (E ∩ S) = wordAnd (pack X E) (pack X S) := by
  funext j
  simp [pack,wordAnd]

theorem insert_pack (X E : Finset G) (i : G) :
    pack X (insert i E) = wordOr (pack X {i}) (pack X E) := by
  funext j
  simp [pack,wordOr]

def compile (X A B T : Finset G) (i : ↥X) (b : Bool) : Word X :=
  pack X (allow A B T i.val b)

theorem word_transition (X A B T E S : Finset G) (i : ↥X) (b : Bool) :
    pack X (S ∩ allow A B T i.val b) = wordAnd (pack X S) (compile X A B T i b) ∧
    pack X (if b then insert i.val E else E) =
      (if b then wordOr (pack X {i.val}) (pack X E) else pack X E) := by
  exact ⟨and_pack ..,by cases b <;> simp [insert_pack]⟩

theorem bit_nonempty (hs : S ⊆ X) :
    S.Nonempty ↔ pack X S ≠ pack X ∅ :=
  ⟨fun h e => h.ne_empty (pack_eq hs (empty_subset _) e),
    fun h => nonempty_iff_ne_empty.mpr (fun e => h (by rw [e]))⟩

noncomputable def index (X : Finset G) : ↥X ≃ Fin X.card :=
  (Fintype.equivFin (↥X)).trans (finCongr (by simp))

/-- This threshold encoding exhibits space. Counter arithmetic acts on
the integer value, independently of the chosen embedding into one word. -/
noncomputable def numeral (X : Finset G) (k : ℕ) : Word X :=
  fun i => decide ((index X i).val < k)

theorem numeral_eq {a b : ℕ} (ha : a ≤ X.card) (hb : b ≤ X.card)
    (h : numeral X a = numeral X b) : a = b := by
  have hh (j : Fin X.card) : j.val < a ↔ j.val < b := by
    simpa [numeral] using congrFun h ((index X).symm j)
  rcases lt_trichotomy a b with hl|he|hg
  · exact False.elim ((Nat.lt_irrefl a) ((hh ⟨a,hl.trans_le hb⟩).mpr hl))
  · exact he
  · exact False.elim ((Nat.lt_irrefl b) ((hh ⟨b,hg.trans_le ha⟩).mp hg))

structure Frame (G : Type) where
  image : Finset G
  live : Finset G
  left : ℕ
  weight : ℕ
  phase : Bool

def Fits (X : Finset G) (z : Frame G) :=
  z.image ⊆ X ∧ z.live ⊆ X ∧ z.left ≤ X.card ∧ z.weight = z.image.card

abbrev Packed (X : Finset G) := Word X × Word X × Word X × Word X × Word X

noncomputable def encode (X : Finset G) (z : Frame G) : Packed X :=
  (pack X z.image,pack X z.live,numeral X z.left,numeral X z.weight,fun _ => z.phase)

theorem frame_inj (hx : X.Nonempty) {z z' : Frame G} (h : Fits X z) (h' : Fits X z')
    (he : encode X z = encode X z') : z = z' := by
  obtain ⟨E,S,r,w,b⟩ := z
  obtain ⟨F,V,q,t,c⟩ := z'
  obtain ⟨i,hi⟩ := hx
  simp only [Fits] at h h'
  simp only [encode,Prod.mk.injEq] at he
  have e1 := pack_eq h.1 h'.1 he.1
  have e2 := pack_eq h.2.1 h'.2.1 he.2.1
  have e3 := numeral_eq h.2.2.1 h'.2.2.1 he.2.2.1
  have e4 := h.2.2.2.trans ((congrArg card e1).trans h'.2.2.2.symm)
  have e5 : b = c := congrFun he.2.2.2.2 ⟨i,hi⟩
  rw [e1,e2,e3,e4,e5]

theorem frame_words (X : Finset G) :
    Fintype.card (Packed X) = (2^X.card)^5 := by
  simp only [Packed,Fintype.card_prod,pack_card]
  ring

def safe (X A B T : Finset G) : List G → Finset G → Finset G → Prop
  | [], E, S => ∀ b, Fits X ⟨E,S,0,E.card,b⟩
  | i::l, E, S =>
    (∀ b, Fits X ⟨E,S,l.length+1,E.card,b⟩) ∧ i ∈ X ∧ i ∉ E ∧
    (insert i E).card = E.card+1 ∧
    safe X A B T l E (S ∩ allow A B T i false) ∧
    safe X A B T l (insert i E) (S ∩ allow A B T i true)

theorem all_frames (A B T : Finset G) (he : E ⊆ X) (hs : S ⊆ X) (hl : Available l E)
    (hl' : l.toFinset ⊆ X) : safe X A B T l E S := by
  induction l generalizing E S with
  | nil => exact fun _ => ⟨he,hs,Nat.zero_le _,rfl⟩
  | cons i l ih =>
    have hc := card_le_card hl'
    rw [List.toFinset_card_of_nodup hl.1,List.length_cons] at hc
    rw [List.toFinset_cons,insert_subset_iff] at hl'
    obtain ⟨hi,_,h0,h1⟩ := available_split hl
    exact ⟨fun _ => ⟨he,hs,hc,rfl⟩,hl'.1,hi,card_insert_of_not_mem hi,
      ih he ((inter_subset_left ..).trans hs) h0 hl'.2,
      ih (insert_subset_iff.mpr ⟨hl'.1,he⟩) ((inter_subset_left ..).trans hs) h1 hl'.2⟩

theorem packed_visit (A B : Finset G) (ht : T ⊆ X) (goal : Option ℕ) :
    safe X A B T X.toList ∅ T ∧ (visit X A B T goal).peak ≤ X.card+1 := by
  refine ⟨all_frames _ _ _ (empty_subset _) ht (start X) (by simp),?_⟩
  simpa [visit] using peak_bound A B T goal X.toList ∅ T

end Grid.Recognition.DFS

