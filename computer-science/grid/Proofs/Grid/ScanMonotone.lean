import Grid.ScanCandidate

/-! The tests without a satisfiability subroutine. -/
namespace Grid.Scan
open Finset Succinct SuccinctCost SignedMono
open Isolation (Term)
open Complexity (Mode)

def positive : Program := .rows .all .input (.shifts .all
  (.either (.check (.subset (.move (.field .t .pos) true) .window) false)
    (.inner .any .input (.check (.subset (.field .u .pos) (.move (.field .t .pos) true)) true))))

def largest : Mask :=
  .inter (.minus .window (.field .t .neg)) (.move .window false)

def negative : Program := .rows .all .input (.shifts .all
  (.inner .any .input (.check (.apart (.field .u .neg) (.move largest true)) true)))

def monoInvariant : Polarity → Program
  | .positive => positive
  | .negative => negative

def cover (p : Polarity) (s t : Source) : Program :=
  let b := match p with
    | .positive => Side.pos
    | .negative => Side.neg
  .rows .all s (.inner .any t (.check (.subset (.field .u b) (.field .t b)) true))

def monoPair (p : Polarity) (m : Mode) : Program :=
  .both (candidate m) (.both (cover p .input .proposed) (cover p .proposed .input))

def monoSearch (p : Polarity) (m : Mode) : Program :=
  .chooseA (.chooseB (monoPair p m))

def compareAll : Program :=
  .both (.rows .all .input (.shifts .any
    (.check (.equal (.move A true) (.field .t .pos)) true)))
    (.shifts .all (.either (.check (.subset (.move A true) .window) false)
      (.rows .any .input (.check (.equal (.move A true) (.field .t .pos)) true))))

def figureProgram : Program :=
  .both (.rows .all .input (.cells .all
    (.either (.check (.member (.field .t .pos) false) true)
      (.check (.member (.field .t .neg) false) true))))
    (.chooseA (.both (.check (.nonempty A) true) compareAll))

variable {G : Type} [AddCommGroup G] [DecidableEq G] (e : State G)

theorem mono_iff (p : Polarity) :
    (monoInvariant p).accept e ↔ translationTest p e.X e.D := by
  cases p <;> simp [monoInvariant,positive,negative,translationTest,positiveTest,negativeTest,
    largest,largestSupport,Program.accept,Fold.eval,Test.eval,Mask.eval,
    State.put,Source.eval,imp_iff_not_or]

theorem cover_iff (p : Polarity) (s t : Source) :
    (cover p s t).accept e ↔ Covers p (s.eval e) (t.eval e) := by
  cases p <;> cases t <;>
    simp [Covers,cover,Program.accept,Fold.eval,Test.eval,Mask.eval,Source.eval,
      State.proposal,State.A,State.B,State.put,SignedMono.support]

theorem compare_all : compareAll.accept e ↔ compares e.X e.D e.A := by
  simp [compareAll,compares,Program.accept,Fold.eval,Test.eval,Mask.eval,
    State.put,Source.eval,A,State.A,imp_iff_not_or]

theorem figure_correct (hc : Clean e.X e.D) :
    figureProgram.accept e ↔ IsFigure e.X (models e.X e.D) := by
  rw [figure_criterion hc,figureProgram,Program.accept]
  exact and_congr (by simp [Program.accept,Source.eval,Test.eval,Mask.eval,State.put,Fold.eval])
    (by
      rw [Program.accept]
      exact exists_congr fun a => and_congr_right fun _ =>
        and_congr (by simp [Program.accept,Test.eval,A,Mask.eval,State.put])
          (by simpa [State.put,State.A] using compare_all (e.put .a a)))


theorem mono_closed (hc : Clean e.X e.D) {p : Polarity} (h : OneSign p e.D) :
    (monoInvariant p).accept e ↔ White.Closed e.X (models e.X e.D) :=
  (mono_iff _ _).trans (one_sign_invariance hc h).symm

theorem mono_dictionary (hc : Clean e.X e.D) {p : Polarity} (h : OneSign p e.D) :
    (Program.both rejectsBlank (monoInvariant p)).accept e ↔ Grid.Dictionary e.X (models e.X e.D) :=
  (and_congr (rejects_iff _) (mono_iff _ _)).trans (one_sign_dictionary hc h).symm

theorem mono_pair (p : Polarity) (m : Mode) (hc : Clean e.X e.D)
    (ha : e.i .a ∈ e.D) (hb : e.i .b ∈ e.D) :
    (monoPair p m).accept e ↔ admissible e.X m e.D e.A e.B ∧
      Covers p e.D e.proposal ∧ Covers p e.proposal e.D :=
  and_congr (candidate_iff e m hc ha hb)
    (and_congr (cover_iff e p .input .proposed) (cover_iff e p .proposed .input))

theorem mono_search {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℤ}
    {F : Finset (Term (ι → ℤ))} {p : Polarity} (h : OneSign p F)
    (hc : Clean (screen n) F) (m : Mode) :
    (monoSearch p m).accept (init (screen n) F) ↔ models (screen n) F ∈ Recognition.family n m := by
  rw [one_sign_search hc h,monoSearch,Program.accept]
  simp only [Subtype.exists,exists_prop]
  apply exists_congr
  intro a
  apply and_congr_right
  intro ha
  rw [Program.accept]
  apply exists_congr
  intro b
  apply and_congr_right
  intro hb
  rw [mono_pair (((init (screen n) F).put .a a).put .b b) p m hc]
  · simp [State.proposal,State.A,State.B,State.put,init]
  · simpa [State.put,init] using ha
  · simpa [State.put,init] using hb

end Grid.Scan
