import Grid.ComplexityAccounting

/-! # Appendix A. Recognition with setup and traversal charges

The charged recognizer uses cardinality tests for full searches and patches.
It returns both a normalized description when successful and a bound in the
scan model. A failed branch can leave some of the charged work unused.
-/
namespace Grid.Recognition.Setup
open Finset
open Complexity (Mode)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {n a : ι → ℤ}
variable {X A B T : Finset (ι → ℤ)} {f L H : Finset (Finset (ι → ℤ))}

theorem product_fits (ha : a ∈ screen n) : volume a ≤ (screen n).card := by
  rw [← screen_card]
  apply card_le_card
  intro u hu
  exact mem_screen.mpr fun i => ⟨(mem_screen.mp hu i).1,
    (mem_screen.mp hu i).2.trans (mem_screen.mp ha i).2⟩

theorem count_registers (hv : Valid (screen n) A B T) (hn : low (A ∪ B) = 0) :
    let D := A ∪ B
    volume (sides D) ≤ (screen n).card ∧
    volume (n - sides D + 1) ≤ (screen n).card := by
  have hd : A ∪ B ∈ shapes (axes ι) (screen n) :=
    mem_shapes.mpr ⟨hv.mask,hn,hv.active.mono hv.allowed⟩
  have hh := shape_bounds hd
  refine ⟨product_fits hh,product_fits (mem_screen.mpr ?_)⟩
  intro i
  have := mem_screen.mp hh i
  simp only [Pi.add_apply,Pi.sub_apply,Pi.one_apply]
  omega

def same (n : ι → ℤ) (x y : ι → ℤ) : Prop := ∀ i ∈ coords n, x i = y i

theorem check_point (hx : (screen n).Nonempty) {x y t : ι → ℤ}
    (hu : Uniform n x) (ht : Uniform n t) (hy : Uniform n y) :
    same n (x+t) y ↔ x+t = y := (coords_eq hx (hu.add ht) hy).symm

/-- Each permission word can be obtained by scans of the indicated colour
using only the retained coordinates and the common unit-axis coordinate. -/
theorem mask_scan (hx : (screen n).Nonempty) (ha : Common n A) (hb : Common n B)
    (ht : Common n T) (i : ↥(screen n)) (b : Bool) (v : ↥(screen n)) :
    DFS.compile (screen n) A B T i b v = true ↔
      v.val ∈ T ∧ ∀ x ∈ (if b then B else A), ¬same n (x+v.val) i.val := by
  rw [DFS.compile,DFS.pack,decide_eq_true_eq,compile_cell]
  apply and_congr_right
  intro hv
  have hc : Common n (if b then B else A) := by split <;> assumption
  have hi := screen_common (Subset.rfl : screen n ⊆ screen n) _ i.property
  exact forall_congr' fun x => forall_congr' fun h =>
    not_congr (check_point hx (hc _ h) (ht _ hv) hi).symm

noncomputable def proposed (n : ι → ℤ) (m : Mode) (f : Finset (Finset (ι → ℤ))) :=
  (DFS.execBuffers (screen n) f).bind (fun p => (prepare n m p.1 p.2).1)

noncomputable def finish (X : Finset (ι → ℤ)) (f : Finset (Finset (ι → ℤ)))
    (c : DFS.Description (ι → ℤ)) :=
  if DFS.execute c.1 c.2.1 c.2.2 none (DFS.inspect c.1.card (X.card-c.2.1.card) f)
      X.toList ∅ c.2.2 () = some () then some c else none

noncomputable def charged (n : ι → ℤ) (m : Mode) (f : Finset (Finset (ι → ℤ))) :=
  let c := proposed n m f
  let (A,B,T) := c.getD (∅,∅,∅)
  (c.bind (finish (screen n) f),
    Fintype.card ι + setup n m f + DFS.visits (screen n) f A B T)

theorem prepare_guard (n : ι → ℤ) (m : Mode) (L H : Finset (Finset (ι → ℤ))) :
    Precheck n m L H ↔
      DFS.good (axes ι) (screen n) (require n m) L H (recover (axes ι) L H) := by
  unfold Precheck
  generalize recover (axes ι) L H = c
  obtain ⟨A,B,T⟩ := c
  exact check_eq _

theorem charged_result (n : ι → ℤ) (m : Mode) (f : Finset (Finset (ι → ℤ))) :
    (charged n m f).1 = DFS.runTest (axes ι) (screen n) f (require n m) := by
  classical
  simp only [charged,proposed,DFS.runTest]
  cases DFS.execBuffers (screen n) f with
  | none => rfl
  | some p =>
    obtain ⟨L,H⟩ := p
    by_cases h : Precheck n m L H
    · simp [prepare,h,(prepare_guard _ _ _ _).mp h,finish]
    · have hh := mt (prepare_guard n m L H).mpr h
      simp [prepare,h,hh]

theorem proposition15_metered (hx : (screen n).Nonempty) (hf : ∀ F ∈ f, F ⊆ screen n)
    (m : Mode) :
    let result := charged n m f
    (result.1.isSome = true ↔ f ∈ family n m) ∧
    (∀ A B T, result.1 = some (A,B,T) ↔
      Valid (screen n) A B T ∧ low (A ∪ B) = 0 ∧ require n m A B T ∧
      f = table (screen n) A B T) ∧
    result.2 ≤ Fintype.card ι + (50*2*6^6 + 10) * 2^(screen n).card := by
  dsimp only
  rw [charged_result]
  exact ⟨DFS.grid_test _ _ _ hf,fun _ _ _ => DFS.runTest_spec _ hf _,metered hx hf m _ _ _⟩

end Grid.Recognition.Setup

