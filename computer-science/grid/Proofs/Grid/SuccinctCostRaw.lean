import Grid.SuccinctCostInput
import Grid.SuccinctCostSearch
import Grid.SuccinctCostDictionary
import Grid.SuccinctCostFigure

/-!
# Theorem 16. End-to-end bounds on explicit DNFs

The input format lists cells and signed term supports. The dimension,
the number of cells, the number of terms and the length of each support
list are at most B. Literal references are to cells of the given screen.
Each test includes its preprocessing bound. Certificate sizes use the
Boolean encodings packetBits and moveBits, whose injectivity is proved
separately. The verifier takes typed certificates, with images supplied
as lists of selected cells and cell indices supplied as cell references.
-/

namespace Grid.SuccinctCost
open Finset Succinct Recognition
open Isolation (Term)
open Complexity (Mode)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {B : ℕ}
variable {X : Finset (Point ι)} {l : List (Raw ι B)}

structure Listing (X : Finset (Point ι)) (l : List (Raw ι B)) : Prop where
  dim : Fintype.card ι ≤ B
  cells : X.card ≤ B
  terms : l.length ≤ B
  refs : ∀ t ∈ l, (∀ x ∈ t.pos, x ∈ X) ∧ (∀ x ∈ t.neg, x ∈ X)

theorem Listing.onScreen (h : Listing X l) :
    ∀ t ∈ input l, t.pos ⊆ X ∧ t.neg ⊆ X := by
  intro t ht
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
  exact ⟨fun x hx => (h.refs a ha).1 x (List.mem_toFinset.mp hx),
    fun x hx => (h.refs a ha).2 x (List.mem_toFinset.mp hx)⟩

theorem Listing.data (h : Listing X l) : Data B X (prepare h.dim l).1 := by
  obtain ⟨hc,_,hs⟩ := clean_prune h.onScreen
  rw [prepare_eq]
  exact ⟨hc,h.dim,h.cells,hs.trans ((List.toFinset_card_le _).trans
    (by rw [List.length_map];exact h.terms))⟩

theorem Listing.same (h : Listing X l) :
    models X (prepare h.dim l).1 = models X (input l) := by
  rw [prepare_eq]
  exact (clean_prune h.onScreen).2.1

theorem figure_raw (h : Listing X l) :
    ((Test.figureVerifier h.data).value = true ↔ IsFigure X (models X (input l))) ∧
    (prepare h.dim l).2 + (Test.figureVerifier h.data).steps ≤ preparationCost B+(B+4)^27 := by
  refine ⟨(Test.figureVerifier h.data).correct.trans ?_,
    Nat.add_le_add (prepare_bound h.dim l h.terms) (Test.figureVerifier h.data).bound⟩
  rw [h.same]

theorem dictionary_raw (h : Listing X l) (hx : X.Nonempty) :
    ¬Dictionary X (models X (input l)) ↔
      ∃ C : Move X, (Test.moveVerifier h.data C).value = true ∧
        3*X.card ≤ 3*B ∧ (prepare h.dim l).2 + (Test.moveVerifier h.data C).steps ≤
          preparationCost B+(B+4)^19 := by
  rw [← h.same,dictionary_coNP h.data hx]
  exact ⟨fun ⟨C,hc,hb⟩ => ⟨C,hc,Nat.mul_le_mul_left _ h.cells,
    Nat.add_le_add (prepare_bound h.dim l h.terms) hb⟩,
    fun ⟨C,hc,_⟩ => ⟨C,hc,(Test.moveVerifier h.data C).bound⟩⟩

variable {n : ι → ℤ}

theorem search_raw (h : Listing (screen n) l) (m : Mode) :
    models (screen n) (input l) ∉ family n m ↔
      ∃ C : Packet (screen n) (prepare h.dim l).1,
        (Test.searchVerifier h.data m C).value = true ∧
        (prepare h.dim l).1.card^2*(screen n).card ≤ B^3 ∧
        (prepare h.dim l).2 + (Test.searchVerifier h.data m C).steps ≤
          preparationCost B+(B+4)^33 := by
  rw [← h.same,search_coNP h.data m]
  have hs : (prepare h.dim l).1.card^2*(screen n).card ≤ B^3 := by
    rw [pow_succ B 2]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left h.data.terms _) h.cells
  exact ⟨fun ⟨C,hc,hb⟩ => ⟨C,hc,hs,Nat.add_le_add (prepare_bound h.dim l h.terms) hb⟩,
    fun ⟨C,hc,_⟩ => ⟨C,hc,(Test.searchVerifier h.data m C).bound⟩⟩

end Grid.SuccinctCost
