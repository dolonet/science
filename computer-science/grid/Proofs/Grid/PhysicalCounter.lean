import Grid.PhysicalPath

/-! A disagreement witness contains one bit for each listed cell.
The bit vector is read only at cell addresses, including when a
translated position must be looked up. -/
namespace Grid.Physical
open Finset Succinct SuccinctCost Scan
open ScanDigits (SignedRow signedSum)
variable {d B : ℕ} {n : Fin d → ℤ}
variable {X : Finset (Point (Fin d))} {l : List (Raw (Fin d) B)}
variable {D : Tape X l} {k i j : ℕ}

def marked (D : Tape X l) (v : Fin X.card → Bool) (x : Arg X 5) : Plan X B 11 :=
  .flip (.all D.listing.cells (fun j =>
    .flip (.both (eqArg x (cellArg j)) (.bit (v j)))))

def color (F : Book D) (r : Reg X l) (f : Family) (v : Fin X.card → Bool)
    (x : Arg X 5) : Plan X B 16 :=
  .both (active F r f x) (marked D v x)

def ticket (F : Book D) (r : Reg X l) (f : Family) (v : Fin X.card → Bool) :
    Plan X B (clauseGrade 17) :=
  noClause F r f (fun s x => invert (!s) (color F r f v x))

def expandVector (D : Tape X l) (v : Fin X.card → Bool) : ↥X → Bool :=
  fun x => v (locate D x).val

theorem vector_onto (D : Tape X l) : Function.Surjective (expandVector D) := by
  intro v
  refine ⟨fun i => v (D.cell i),?_⟩
  funext x
  exact congrArg v (locate D x).property

variable {E : Tape (screen n) l}

theorem marked_spec (hn : ∀ i, 1 ≤ n i) (E : Tape (screen n) l)
    (v : Fin (screen n).card → Bool) (x : Arg (screen n) 5) :
    (marked E v x).answer E = true ↔
      ∃ h : denote E x.val ∈ screen n, expandVector E v ⟨denote E x.val,h⟩ = true := by
  rw [marked,flip_answer,plan_all]
  simp only [flip_answer,both_answer,eq_spec hn,bit_answer,cell_meaning]
  push_neg
  constructor
  · rintro ⟨i,hi,hv⟩
    have hh : denote E x.val ∈ screen n := hi.symm ▸ (E.cell i).property
    refine ⟨hh,?_⟩
    have he : (⟨denote E x.val,hh⟩ : ↥(screen n)) = E.cell i := Subtype.ext hi
    rw [he,expandVector,locate_at]
    exact hv
  · rintro ⟨h,hv⟩
    exact ⟨(locate E ⟨_,h⟩).val,(congrArg Subtype.val (locate E ⟨_,h⟩).property).symm,hv⟩

theorem color_hit (hn : ∀ i, 1 ≤ n i) (F : Book E) (r : Reg (screen n) l) (f : Family)
    (v : Fin (screen n).card → Bool) (x : Arg (screen n) 5) :
    (color F r f v x).answer E = true ↔
      denote E x.val ∈ assignment r.frame f (expandVector E v) := by
  rw [color,both_answer,active_spec hn,marked_spec hn,assignment,mem_filter]

theorem ticket_spec (hn : ∀ i, 1 ≤ n i) (F : Book E) (r : Reg (screen n) l) (f : Family) :
    (∃ v, (ticket F r f v).answer E = true) ↔ disagree r.frame f := by
  rw [disagree,(vector_onto E).exists]
  apply exists_congr
  intro v
  let Y := assignment r.frame f (expandVector E v)
  let P : Implication.Lit (Point (Fin d)) → Prop :=
    fun u => if u.2 then u.1 ∈ Y else u.1 ∉ Y
  have ht (t : Isolation.Term (Point (Fin d))) : satisfiesAll P t ↔ t.holds Y := by
    simp [satisfiesAll,P,Isolation.Term.holds,Finset.subset_iff,disjoint_left]
  rw [ticket,no_clause hn F r f _ P]
  · simp only [ht,Y]
  · intro s x
    cases s <;> simp only [invert_answer,P,Y,Bool.not_false,Bool.not_true,
      Bool.false_eq_true,if_false,if_true] <;> simp [← color_hit hn F r f v]

end Grid.Physical
