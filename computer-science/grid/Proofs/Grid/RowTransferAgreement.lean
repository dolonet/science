import Grid.RowTransferBook

/-! Composition point for the signed writers. It suffices to preserve
the collection of terms. Extra copies of a row or a literal do not
change any of the five answers. -/
namespace Grid.RowTransfer
open Finset Complexity.Row Complexity.Stream
open BudgetVerify (rowEmbedding)
open Succinct
open Isolation (Term)
variable {n B : ℕ}

open BookTape (RawRow bookTape bookRows)
open Physical Scan
open SuccinctCost (Raw Listing)
variable {rs : List (RawRow n)}

theorem same_input (hs : Sized B rs) {p q w N : ℕ} {xs : List Record} {P : Prop}
    (h : realizes n p q w N xs P) (he : rowFormula rs = (tape xs).toFinset) :
    Match n p q w (SuccinctCost.input (printed hs)) P := by
  rw [formula_eq,he]
  exact transfer h

theorem agreed (hs : Sized B rs) (hn : 0 < n) (hb : n ≤ B) (hr : rs.length ≤ B)
    {p q w N : ℕ} {xs : List Record} {P : Prop}
    (h : realizes n p q w N xs P) (he : rowFormula rs = (tape xs).toFinset) :
    let T := asPort hs hn hb hr
    let a := signedMethod p q
    (T.bits = BookTape.tape B n column rs) ∧
    (∀ m, Wire.Recognizes T (mode a) (searchAt a m) P) ∧
      Wire.Recognizes T (mode a) (invAt a) P ∧ Wire.Recognizes T (mode a) (dictAt a) P := by
  obtain ⟨hl,ha,hd,hc⟩ := same_input hs h he
  have hw : Signs (printed hs) p q := fun t ht => ⟨(hl t ht).1,(hl t ht).2.1⟩
  have hx : ∀ i, 1 ≤ side n i := fun i => by unfold side; omega
  obtain ⟨a,c,g⟩ := Wire.five hx (asPort hs hn hb hr)
    (signed_upper hx (directory hs hn hb hr) hw)
  refine ⟨rfl,?_,?_,?_⟩
  · intro m
    rw [← ha m]; exact a m
  · rw [← hc]; exact c
  · rw [← hd]; exact g

end Grid.RowTransfer
