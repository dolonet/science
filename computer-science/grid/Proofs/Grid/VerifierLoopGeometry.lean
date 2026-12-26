import Grid.VerifierLoop

/-! Interpretation of indexed cells, truth-table rows and records.
The inverse permutations are used only in the mathematical interpretation. -/
namespace Grid.Verifier.Loop
open Gate Finset

abbrev Window (d : ℕ) := Finset (Fin d → ℤ)
variable {d n N r k : ℕ} {X : Window d}

structure Layout (X : Window d) (n N : ℕ) where
  cell : Fin n ≃ ↥X
  row : Fin N ≃ Address X

namespace Layout
variable (L : Layout X n N)

def pair : P n ≃ Pair X := Equiv.prodCongr L.cell L.cell

def slot : Slot n ≃ Field X :=
  Equiv.sumCongr L.cell (Equiv.sumCongr L.cell L.pair)

def unpack (w : Fin r → Slot n → Bool) : Payload X r :=
  fun i j => w i (L.slot.symm j)

def pack (w : Payload X r) : Fin r → Slot n → Bool :=
  fun i j => w i (L.slot j)

theorem unpack_pack (w : Payload X r) : L.unpack (L.pack w) = w := by
  funext i j
  simp [unpack,pack]

theorem pack_unpack (w : Fin r → Slot n → Bool) : L.pack (L.unpack w) = w := by
  funext i j
  simp [unpack,pack]

def entries (b : Fin k → Bool) (f : Address X → Bool) (w : Fin r → Slot n → Bool) :
    Arrays d n N r k where
  coord i := (L.cell i).val
  address e i := decide ((L.cell i).val ∈ (L.row e).val)
  truth e := f (L.row e)
  rules := w
  budget := b

theorem size : n = X.card ∧ N = 2^X.card := by
  constructor
  · simpa using Fintype.card_congr L.cell
  · simpa [Address] using Fintype.card_congr L.row

variable (b : Fin k → Bool) (f : Address X → Bool) (w : Fin r → Slot n → Bool)

theorem diff_spec (p q : P n) :
    eval (read (L.entries b f w)) (diff d n N r k p q) = true ↔
      delta (L.pair p) = delta (L.pair q) := by
  rw [diff,eval_over]
  simp only [eval_bit,read,entries,decide_eq_true_eq]
  exact ⟨fun h => funext h,fun h => congrFun h⟩

theorem fits_one (i : Fin n) (p : P n) :
    eval (read (L.entries b f w)) (found fun j => diff d n N r k (j,i) p) = true ↔
      (L.cell i).val + delta (L.pair p) ∈ X := by
  rw [eval_found]
  simp only [diff_spec]
  constructor
  · rintro ⟨j,h⟩
    change (L.cell j).val - (L.cell i).val = delta (L.pair p) at h
    rw [add_comm,← sub_eq_iff_eq_add.mp h]
    exact (L.cell j).property
  · intro h
    obtain ⟨j,hj⟩ := L.cell.surjective ⟨_,h⟩
    refine ⟨j,?_⟩
    change (L.cell j).val - (L.cell i).val = _
    rw [hj]
    simp

theorem colour_spec (e : Fin N) (i : Fin n) (p : P n) :
    eval (read (L.entries b f w)) (colour d n N r k e i p) = true ↔
      (L.cell i).val + delta (L.pair p) ∈ (L.row e).val := by
  rw [colour,eval_found]
  simp only [eval_both,diff_spec]
  simp only [eval_bit,read,entries,decide_eq_true_eq]
  constructor
  · rintro ⟨j,h,hh⟩
    change (L.cell j).val - (L.cell i).val = delta (L.pair p) at h
    rw [add_comm,← sub_eq_iff_eq_add.mp h]
    exact hh
  · intro h
    obtain ⟨j,hj⟩ := L.cell.surjective ⟨_,mem_powerset.mp (L.row e).property h⟩
    refine ⟨j,?_,by rw [hj]; exact h⟩
    change (L.cell j).val - (L.cell i).val = _
    rw [hj]
    simp
end Layout
end Grid.Verifier.Loop
