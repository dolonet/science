import Grid.FlowPath

/-! Local alphabets. Neither deterministic case needs a certificate.
For a negative certificate take one bit per cell. For the width-two
case read cursor choices in their order of use. -/
namespace Grid.Physical
open Finset Succinct SuccinctCost Scan
open ScanDigits (SignedRow signedSum)
variable {d B : ℕ} {n : Fin d → ℤ}
variable {X : Finset (Point (Fin d))} {l : List (Raw (Fin d) B)}
variable {D : Tape X l} {k i j : ℕ}
variable {E : Tape (screen n) l}
variable {b : Engine}

def Letter (X : Finset (Point (Fin d))) : Engine → Type
  | .plain | .horn _ => Empty
  | .path => IndexedChoice X
  | .counterexample => Bool

def block (X : Finset (Point (Fin d))) : Engine → ℕ
  | .plain | .horn _ => 0
  | .path => 4*X.card+3
  | .counterexample => X.card

def imageBlock (F : Book D) (r : Reg X l) (f : Family) : ReaderStep Bool :=
  fun s =>
    let t := s.take X.card
    ((ticket F r f (fun j => (t.get? j.val).getD false)).answer D,s.drop X.card)

def request (F : Book D) (r : Reg X l) (f : Family) :
    (b : Engine) → ReaderStep (Letter X b)
  | .plain => ReaderStep.bit false
  | .horn k => ReaderStep.bit (!(hornRun F r f k).1)
  | .path => pathBlock (indexMachine F r f)
  | .counterexample => imageBlock F r f

theorem image_exact (F : Book D) (r : Reg X l) (f : Family) (v : Bool)
    (h : (∃ x, (ticket F r f x).answer D = true) ↔ v = true) :
    ReaderStep.Exact (imageBlock F r f) v X.card := by
  refine ⟨fun _ h' => h.mp ⟨_,h'⟩,?_⟩
  have he : ∃ x, (ticket F r f x).answer D = v := by
    by_cases hv : v = true
    · obtain ⟨x,hx⟩ := h.mpr hv
      exact ⟨x,hx.trans hv.symm⟩
    · exact ⟨fun _ => false,Bool.eq_iff_iff.mpr ⟨fun hx => h.mp ⟨_,hx⟩,fun ht => (hv ht).elim⟩⟩
  obtain ⟨x,hx⟩ := he
  let t := fill (X:=X) x
  refine ⟨t.val,t.property,fun s => ?_⟩
  have ht : (fun j : Fin X.card => (t.val.get? j.val).getD false) = x := by
    funext j
    rw [List.get?_eq_get (show j.val < t.val.length by rw [t.property]; exact j.isLt)]
    exact read_fill x j
  have ha := List.take_left t.val s
  have hb := List.drop_left t.val s
  rw [t.property] at ha hb
  simp only [imageBlock,ha,hb,ht,hx]

theorem request_exact (hn : ∀ i, 1 ≤ n i) (F : Book E) (r : Reg (screen n) l) (f : Family)
    (b : Engine) (v : Bool) (h : v = true ↔ checker r.frame f b) :
    ReaderStep.Exact (request F r f b) v (block (screen n) b) := by
  cases b with
  | plain =>
    have hv : v = false := Bool.eq_iff_iff.mpr (by simpa [checker] using h)
    rw [hv]
    exact ReaderStep.exact_bit _
  | horn k =>
    have hv : v = !(hornRun F r f k).1 := by
      rw [(horn_spec hn F r f k).1]
      exact Bool.eq_iff_iff.mpr (by simpa [checker] using h)
    rw [hv]
    exact ReaderStep.exact_bit _
  | counterexample => exact image_exact F r f v ((ticket_spec hn F r f).trans h.symm)
  | path =>
    apply pathBlock_exact
    have hc : 2*(indexMachine F r f).fuel.val+3 = 4*(domain r.frame f).card+3 := by
      rw [index_machine]
      change 2*(fuel F r f).val+3 = _
      rw [fuel_spec hn F]
      omega
    rw [hc]
    exact (indexed_paths hn F r f).trans h.symm

end Grid.Physical
