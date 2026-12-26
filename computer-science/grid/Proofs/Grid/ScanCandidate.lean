import Grid.ScanLanguage

/-! No rank sorting is needed. A pair of input indices supplies the two
colours. Every feasible occurrence of both colours must be tried. -/
namespace Grid.Scan
open Finset Succinct SuccinctCost Signed
open Isolation (Term)
open Complexity (Mode)

def A := Mask.field .a .pos
def B := Mask.field .b .neg
def U := Mask.union A B
def fitsHere := Test.subset (.move U true) .window
def appears : Program :=
  .both (.rows .any .input (.check (.equal (.move A true) (.field .t .pos)) true))
        (.rows .any .input (.check (.equal (.move B true) (.field .t .neg)) true))

def full : Program := .shifts .all (.either (.check fitsHere false) appears)
def box : Program := .cells .all (.either (.check (.member U false) true)
  (.shifts .any (.both (.check fitsHere true) (.check (.member .window true) false))))

def restriction : Mode → Program
  | .R => .check .yes true
  | .S => full
  | .I => .both full box

def candidate (m : Mode) : Program :=
  .both (.either (.check (.nonempty A) true) (.check (.nonempty B) true))
    (.both (.check (.apart A B) true) (restriction m))

variable {G : Type} [AddCommGroup G] [DecidableEq G] (e : State G)

theorem appears_iff : appears.accept e ↔ occurs e.D e.A e.B e.z := by
  simp [appears,Program.accept,Fold.eval,Test.eval,Mask.eval,Source.eval,
    State.put,A,B,State.A,State.B,occurs]

theorem full_iff : full.accept e ↔ fullTest e.X e.D e.A e.B := by
  simp [full,fullTest,Program.accept,Fold.eval,appears_iff,Test.eval,
    fitsHere,U,A,B,Mask.eval,State.A,State.B,imp_iff_not_or,State.put,Source.eval,occurs]

theorem box_iff : box.accept e ↔ closedTest e.X (e.A ∪ e.B) := by
  simp only [box,Program.accept,Fold.eval,Test.eval,Mask.eval,closedTest,fitsHere,U,A,B,
    State.A,State.B,Bool.false_eq_true,↓reduceIte]
  apply forall_congr'
  intro x
  apply forall_congr'
  intro _
  rw [imp_iff_not_or,or_comm]
  push_neg
  rfl

theorem candidate_iff (m : Mode) (hc : Clean e.X e.D)
    (ha : e.i .a ∈ e.D) (hb : e.i .b ∈ e.D) :
    (candidate m).accept e ↔ admissible e.X m e.D e.A e.B := by
  have hr : (restriction m).accept e ↔ guard e.X e.D e.A e.B m := by
    cases m with
    | R => exact Iff.rfl
    | S => exact full_iff _
    | I => exact and_congr (full_iff _) (box_iff _)
  simp only [candidate,Program.accept,Test.eval,Mask.eval,A,B,↓reduceIte,admissible,hr]
  exact and_congr_right fun hn => and_congr_right fun _ =>
    guard_iff hc (union_subset (hc _ ha).1 (hc _ hb).2.1) (union_ne.mpr hn) _

def equivalence (k : Case) : Program :=
  .both (.rows .all .input (.compare k .proposed))
    (.rows .all .proposed (.compare k .original))

def recognize (k : Case) (m : Mode) : Program :=
  .chooseA (.chooseB (.both (candidate m)
    (.both (.check (.narrow k) true) (equivalence k))))

def invariant (k : Case) : Program := .shifts .all (.rows .all .input (.compare k .translated))
def rejectsBlank : Program := .rows .all .input (.check (.nonempty (.field .t .pos)) true)
def dictionary (k : Case) : Program := .both (invariant k) rejectsBlank

theorem equivalence_iff (k : Case) :
    (equivalence k).accept e ↔ agree k e.X e.D e.proposal := by
  simp [equivalence,Program.accept,agree,Family.eval,Fold.eval,Source.eval,
    State.proposal,State.A,State.B,State.put]


theorem recognize_iff (k : Case) (m : Mode) (hc : Clean e.X e.D) :
    (recognize k m).accept e ↔ searchCheck k m e.X e.D := by
  rw [recognize,Program.accept,searchCheck]
  apply exists_congr
  intro a
  apply and_congr_right
  intro ha
  rw [Program.accept]
  apply exists_congr
  intro b
  apply and_congr_right
  intro hb
  rw [Program.accept,candidate_iff ((e.put .a a).put .b b) m hc,Program.accept,equivalence_iff]
  · simp [tryPair,Program.accept,Test.eval,State.proposal,State.A,State.B,State.put]
  · simpa [State.put] using ha
  · simpa [State.put] using hb

theorem invariant_iff (k : Case) :
    (invariant k).accept e ↔ closedCheck k e.X e.D := by
  simp [invariant,closedCheck,Program.accept,Family.eval,Fold.eval,Source.eval,State.put]

theorem rejects_iff : rejectsBlank.accept e ↔ ∀ t ∈ e.D, t.pos.Nonempty := by
  simp [rejectsBlank,Program.accept,Test.eval,Mask.eval,Fold.eval,Source.eval,State.put]

theorem closed_correct {k : Case} (hw : k.width e.D) :
    (invariant k).accept e ↔ White.Closed e.X (models e.X e.D) :=
  (invariant_iff e k).trans (closed_check hw)

theorem dictionary_correct {k : Case} (hw : k.width e.D) :
    (dictionary k).accept e ↔ Grid.Dictionary e.X (models e.X e.D) :=
  (and_congr (invariant_iff e k) (rejects_iff e)).trans (dictionary_check hw)

theorem recognition_correct {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℤ}
    {F : Finset (Term (ι → ℤ))} {k : Case} (hw : k.width F)
    (hc : Clean (screen n) F) (m : Mode) :
    (recognize k m).accept (init (screen n) F) ↔ models (screen n) F ∈ Recognition.family n m :=
  (recognize_iff (init (screen n) F) k m hc).trans (search_check hw hc m)

end Grid.Scan
