import Grid.RegisterScript

/-! A single finite procedure on raw bits. The initial register
file and vector are empty. A malformed file counts as a failure
certificate exactly for the complementary verifier. -/
namespace Grid.Register
variable {ι κ : Type}
open Physical Physical.Direct Physical.Static
open Scan (Engine Family Side Fold)
variable {l : Limit} {a b : ℕ}

variable {C : Context ι} {x : ι → Document l}
variable {u : ∀ i, Sub a b (x i).m (x i).t}

variable {e : Engine}

def initial (x : Bits) : Store := ⟨x,fun _ => 0,[]⟩

theorem plain_calls (l : Limit) : Consults l .plain := by
  intro ι a b C x u _ _ _ _
  exact Runs.bit (Test.const false)

theorem document_code (F : Fields l) (Q : Consults l e) (h : Linked C x) (hw : Free e C) (p : Scan.Program) :
    Runs e C (fun i => root (x i).data e p) := by
  have he : Bound C x (fun _ => empty) :=
    ⟨h,fun j => Fin.elim0 j,fun j => Fin.elim0 j⟩
  apply (script F Q (program e p) he (v:=fun _ _ => false) (.inl (fun _ _ => rfl)) hw).congr
  intro i
  rw [interpret,Static.program_eq]; rfl

theorem total (F : Fields l) (Q : Consults l e) (p : Scan.Program) :
    ∃ z : Procedure e, ∀ x w : Bits,
      (z.eval (initial x) w).1 = Recognize.test l.policy e p x w := by
  obtain ⟨g,hg⟩ := (F.valid initial).expression
  obtain ⟨z,hz⟩ := document_code F Q (x:=id) (C:=fun d : Document l => initial d.bits)
    (fun _ => rfl) (.inr (fun _ => rfl)) p
  refine ⟨.branch g z (.base (.lit e.reverse.toNat)),fun x w => ?_⟩
  have hh : g.test (initial x) = RectReader.valid l.policy x := hg x
  rw [Procedure.eval,hh]
  split
  · rename_i h
    let d : Document l := ⟨x,h⟩
    exact (congrArg (fun r : Step => (r w).1) (hz d)).trans (root_eq d e p w)
  · rename_i h
    have hr := (Recognize.reject (r:=l.policy) (x:=x) (y:=Recognize.figure)
      (fun he => h ((RectReader.exact_port _ _).mpr he))).2 e p w
    rw [hr,Procedure.eval,ReaderStep.bit,Expr.test,Expr.eval]
    cases e.reverse <;> rfl

theorem whole (F : Fields .any) :
    ∃ z : Expr, ∀ x, z.test (initial x) = true ↔ Recognize.Yes RectReader.anyWidth Recognize.figure x := by
  obtain ⟨p,hp⟩ := total F (plain_calls _) Scan.figureProgram
  refine ⟨plain p,fun x => ?_⟩
  have he := hp x []
  rw [plain_eq] at he
  exact (he ▸ Iff.rfl : (plain p).test (initial x) = true ↔
    Recognize.test Limit.any.policy .plain Scan.figureProgram x [] = true).trans
      ((Recognize.upper.2.2.2.2 x).2 (.inl rfl))

end Grid.Register
