import Grid.ScanPropagation

/-! Uniform scan programs, their answers on the actual five predicates,
and resource bounds on frames, visits, path guesses and propagation. -/
namespace Grid.Scan
open Finset Succinct Signed SignedMono
open Isolation (Term)
open Complexity (Mode)

variable {G : Type} [AddCommGroup G] [DecidableEq G]
variable {X : Finset G} {D : Finset (Term G)}

def Computes (p : Program) (b : Engine) (X : Finset G) (D : Finset (Term G)) (P : Prop) :=
  p.uses b ∧ (p.run b (emptyFrame X D) ↔ sense b P)

theorem compute (p : Program) (b : Engine) (hc : Clean X D) (h : p.uses b)
    {P : Prop} (hp : p.accept (init X D) ↔ P) : Computes p b X D P := by
  refine ⟨h,?_⟩
  rw [run_exec hc b _ p h,execution,init_frame,hp]

theorem whole_figure (hc : Clean X D) :
    Computes figureProgram .plain X D (IsFigure X (models X D)) :=
  compute _ _ hc (by simp [figureProgram,compareAll,Program.uses])
    (figure_correct (init X D) hc)

def Case.engine : Signed.Case → Engine
  | .two => .path
  | .horn k => .horn k
  | .general => .counterexample

theorem engine_kind (k : Signed.Case) : (Case.engine k).kind = some k := by cases k <;> rfl

theorem candidate_uses (m : Mode) (b : Engine) : (candidate m).uses b := by
  cases m <;> simp [candidate,restriction,full,appears,box,Program.uses]

variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℤ}
variable {F : Finset (Term (ι → ℤ))}

theorem mixed (hc : Clean (screen n) F) {k : Signed.Case} (hw : k.width F) :
    let b := Case.engine k
    let X := screen n
    let Y := models X F
    (∀ m, Computes (recognize k m) b X F (Y ∈ Recognition.family n m)) ∧
      Computes (invariant k) b X F (White.Closed X Y) ∧
      Computes (dictionary k) b X F (Grid.Dictionary X Y) := by
  refine ⟨fun m => compute _ _ hc ?_ (recognition_correct hw hc m),
    compute _ _ hc ?_ (closed_correct (init _ _) hw),
    compute _ _ hc ?_ (dictionary_correct (init _ _) hw)⟩
  · exact ⟨candidate_uses m _,trivial,engine_kind _,engine_kind _⟩
  · exact engine_kind _
  · exact ⟨engine_kind _,trivial⟩

theorem one_sign (hc : Clean (screen n) F) {p : Polarity} (hp : OneSign p F) :
    let X := screen n
    let Y := models X F
    (∀ m, Computes (monoSearch p m) .plain X F (Y ∈ Recognition.family n m)) ∧
      Computes (monoInvariant p) .plain X F (White.Closed X Y) ∧
      Computes (.both rejectsBlank (monoInvariant p)) .plain X F (Grid.Dictionary X Y) := by
  have h : (monoInvariant p).uses .plain := by
    cases p <;> simp [monoInvariant,positive,negative,Program.uses]
  refine ⟨fun m => compute _ _ hc ?_ (mono_search hp hc m),
    compute _ _ hc h (mono_closed (init _ _) hc hp),
    compute (.both rejectsBlank (monoInvariant p)) .plain hc ⟨trivial,h⟩ (mono_dictionary (init _ _) hc hp)⟩
  exact ⟨candidate_uses _ _,trivial,trivial⟩

theorem resource_bounds (hc : Clean X D) (p : Program) :
    (∃ pack : Frame X D → Fin (2 ^ (15 * (scale X D).size)), Function.Injective pack) ∧
    (∃ pack : PathFrame X → Fin (2 ^ (5 * ((2*X.card+2).size))), Function.Injective pack) ∧
    (∀ r : Frame X D, p.visits r ≤ fan X D ^ p.depth) ∧
    (∀ (r : Frame X D) f, 2 * (domain r f).card ≤ 2*X.card) ∧
    (∀ (r : Frame X D) f k, SignedHorn.signedWork k (domain r f) (constraints r f) ≤
      SignedHorn.workBound X.card (2*X.card+fan X D) (2*X.card+1)) :=
  ⟨frame_bits ..,path_bits _,visit_bound _,fun _ _ =>
    Nat.mul_le_mul_left _ (card_le_card (domain_sub ..)),propagation_bound hc⟩

end Grid.Scan
