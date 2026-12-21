import ParityInterpolation
import LiteralBound

/-! The interpolation rule as an actual table, with a syntactic bound
on occurrences of each signed variable, including padded rows. -/
namespace DG29.Literal
open Specialize Andreev.Projection
open scoped Classical
noncomputable section

variable {K : Type} [Field K] {n k : ℕ} (x : Fin n ↪ K) (Z : Finset K)
    (d : Fin n → K)

def row (i : Fin n) (y : K) : Cell (Fin n) :=
  if y = 0 then .literal i false
  else if y = d i then .literal i true else .constant false

def parityMatrix (a y : K) : Cell (Fin n) :=
  if h : ∃ i, x i = a then row d h.choose y
  else .constant (decide (a ∈ Z → y = 0))

theorem matrix_width : Width (parityMatrix x Z d) 1 := by
  intro i b
  have pair (z : Places (parityMatrix x Z d) i b) :
      z.val = (x i, if b then d i else 0) := by
    rcases z with ⟨⟨a,y⟩,h⟩
    change (a,y) = _
    change parityMatrix x Z d a y = _ at h
    unfold parityMatrix at h
    split at h
    next he =>
      have ha := he.choose_spec
      unfold row at h
      split at h
      next hy =>
        obtain ⟨h1,h2⟩ := Cell.literal.inj h
        rw [← h1, ← h2, ha, hy]
        rfl
      next =>
        split at h
        next hy =>
          obtain ⟨h1,h2⟩ := Cell.literal.inj h
          rw [← h1, ← h2, ha, hy]
          rfl
        next => contradiction
    next => contradiction
  exact ⟨⟨fun _ => 0, fun u v _ => Subtype.ext ((pair u).trans (pair v).symm)⟩⟩

theorem row_bit (hd : ∀ i, d i ≠ 0) (z : Fin n → Bool) (i : Fin n) (y : K) :
    Cell.bit z (row d i y) = true ↔ y = if z i then d i else 0 := by
  by_cases hy : y = 0
  · subst y
    cases h : z i <;> simp [row,Cell.bit,h,(hd i).symm]
  · cases h : z i <;> by_cases he : y = d i <;> simp [row,Cell.bit,h,hy,he,hd i]

theorem data_row (i : Fin n) (y : K) :
    parityMatrix x Z d (x i) y = row d i y := by
  have h : ∃ j, x j = x i := ⟨i,rfl⟩
  rw [parityMatrix,dif_pos h,x.injective h.choose_spec]

theorem fits_iff (hs : Disjoint (Finset.univ.map x) Z) (hd : ∀ i, d i ≠ 0)
    (z : Fin n → Bool) (f : BoundedPolynomial K k) :
    Fits (parityMatrix x Z d) z f ↔
      (∀ a ∈ Z, f.val.eval a = 0) ∧
      ∀ i, f.val.eval (x i) = if z i then d i else 0 := by
  constructor
  · intro h
    constructor
    · intro a ha
      have h' : ¬ ∃ i, x i = a := by
        rintro ⟨i,rfl⟩
        exact Finset.disjoint_left.mp hs (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩) ha
      have := h a
      rw [parityMatrix,dif_neg h',Cell.bit,decide_eq_true_eq] at this
      exact this ha
    · intro i
      have := h (x i)
      rwa [data_row,row_bit d hd] at this
  · rintro ⟨hz,hv⟩ a
    by_cases h : ∃ i, x i = a
    · obtain ⟨i,rfl⟩ := h
      rw [data_row,row_bit d hd]
      exact hv _
    · rw [parityMatrix,dif_neg h,Cell.bit,decide_eq_true_eq]
      exact hz a

theorem once_upper (K : Type) [Field K] [Fintype K] [CharP K 2]
    (hn : 2 ≤ n) (hk : n - 2 ≤ k) (hq : k+2 ≤ Fintype.card K) :
    ∃ S : K → K → Cell (Fin n), Width S 1 ∧ ComputesEven S k := by
  obtain ⟨x⟩ : Nonempty (Fin n ↪ K) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin]; omega)
  obtain ⟨Z,d,hs,_,hd,he⟩ := parityInterpolation_padded hn hk hq x
  refine ⟨parityMatrix x Z d, matrix_width _ _ _, fun z => ?_⟩
  rw [he z]
  exact exists_congr (fits_iff x Z d hs hd z)

theorem exact_below_end (K : Type) [Field K] [Fintype K] [CharP K 2]
    (hn : 2 ≤ n) (hq : k+2 ≤ Fintype.card K) :
    (∃ S : K → K → Cell (Fin n), Width S 1 ∧ ComputesEven S k) ↔ n-2 ≤ k := by
  refine ⟨?_,fun hk => once_upper K hn hk hq⟩
  rintro ⟨S,h,he⟩
  simpa only [Fintype.card_fin] using once_lower S h he

#print axioms matrix_width
#print axioms fits_iff
#print axioms once_upper
#print axioms exact_below_end
end
end DG29.Literal
