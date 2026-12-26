import Grid.VerifierFixedBounds

/-! The row verifier uses the actual input wires of the Min-DNF reduction.
Rewiring turns an image address in the grid into a table port. -/
namespace Grid.Verifier
open Finset Gate Complexity Complexity.Row Complexity.Projection Fixed
variable {s : Shape}

abbrev Evidence (s : Shape) :=
  Count (cells s.1).card ⊕ Data (cells s.1).card

def rowRoute (s : Shape) : Input (cells s.1) s.2 → TablePort s ⊕ Evidence s
  | .inl a => .inl (.inr a)
  | .inr (.inl r) => .inr (.inl r)
  | .inr (.inr (.inl i)) => .inr (.inr i)
  | .inr (.inr (.inr E)) => .inl (.inl (imageOf s.1 E.val))

noncomputable def rowVerifier (s : Shape) (full : Bool) :=
  rewire (rowRoute s) (Fixed.check (cells s.1) full s.2).2

def rowData (x : TableData s) (w : Evidence s → Bool) : TablePort s ⊕ Evidence s → Bool :=
  Sum.elim (tableBits s x) w

def tableOnGrid (x : TableData s) : Address (cells s.1) → Bool :=
  fun E => x.1 (imageOf s.1 E.val)

theorem collect_bits {G : Type} [DecidableEq G] (X : Finset G)
    (f : Address X → Bool) (E : Finset G) :
    E ∈ (univ.filter (fun F : Address X => f F = true)).image Subtype.val ↔
      ∃ F : Address X, f F = true ∧ F.val = E := by
  simp only [mem_image,mem_filter,mem_univ,true_and]

theorem tableOnGrid_eq (x : TableData s) :
    asTable x =
    (univ.filter (fun E : Address (cells s.1) => tableOnGrid x E = true)).image Subtype.val := by
  ext E
  rw [asTable,mem_rowTable,collect_bits]
  constructor
  · rintro ⟨y,hy,rfl⟩
    let F : Address (cells s.1) := ⟨support y,mem_powerset.mpr (support_sub y)⟩
    have hh : tableOnGrid x F = true := by
      change x.1 (imageOf s.1 (support y)) = true
      rwa [image_support]
    exact ⟨F,hh,rfl⟩
  · rintro ⟨F,hF,rfl⟩
    exact ⟨imageOf s.1 F.val,hF,support_image (mem_powerset.mp F.property)⟩

theorem row_eval (full : Bool) (x : TableData s) (w : Evidence s → Bool) :
    eval (rowData x w) (rowVerifier s full) =
      eval (fill x.2 (w ∘ Sum.inl) (w ∘ Sum.inr) (tableOnGrid x))
        (Fixed.check (cells s.1) full s.2).2 := by
  rw [rowVerifier,rewire_eval]
  apply congrArg (fun a => eval a _)
  funext j
  rcases j with i|i|i|E <;> rfl

theorem row_spec (hs : 0 < s.1) (full : Bool) (x : TableData s) :
    (budget full).yes s x ↔ ∃ w, eval (rowData x w) (rowVerifier s full) = true := by
  change Certificate.Dictionary (cells s.1) full (asTable x) (value x.2) ↔ _
  rw [tableOnGrid_eq, Fixed.correct (axes Unit) (cells_nonempty hs)]
  constructor
  · rintro ⟨t,w,h⟩
    exact ⟨Sum.elim t w,by rw [row_eval]; exact h⟩
  · rintro ⟨w,h⟩
    rw [row_eval] at h
    exact ⟨_,_,h⟩

theorem row_bounds (s : Shape) (full : Bool) :
    let m := 2^s.1+s.2
    Fintype.card (Evidence s) ≤ witnessBound m ∧
    (rowVerifier s full).cost ≤ fixedBound m := by
  have hw := data_bound (cells s.1) s.2
  have hf := fixed_size (cells s.1) full s.2
  rw [cells_card] at hw
  rw [cost_eq] at hf
  dsimp only
  constructor
  · unfold Evidence
    rw [cells_card]
    exact hw
  · rw [cost_eq]
    simpa only [cells_card] using hf

/-- Acceptance of the concrete projected input is equivalent to existence
of a DNF with at most the specified binary budget. -/
theorem projected (full : Bool) (x : TableData s) :
    minimum.yes s x ↔ ∃ w,
      eval (rowData (s:=enlarge s) (insertBits s x) w) (rowVerifier (enlarge s) full) = true := by
  rw [← table_correct full s x,row_spec (by simp [enlarge])]

end Grid.Verifier
