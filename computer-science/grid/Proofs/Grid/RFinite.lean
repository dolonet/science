import Grid.RegisterClassification
import Grid.RFiniteMany
import Grid.RFiniteRounds

/-! Lower the complete non-path register controller to the finite
polynomial language. The output pair retains the witness suffix
throughout the lowering. -/
namespace Grid.Register.RFinite
open FiniteProgram Physical
open FiniteProgram.Realized
open Scan (Engine)

theorem procedure {e : Engine} (p : Procedure e) (h : e ≠ .path) {α : Type} [Data α]
    (C : Context α) (H : ContextBound C) :
    Realized (fun z : α × Bits => p.eval (C z.1) z.2) := by
  induction p generalizing α with
  | base p => exact ((test_code p C H).comp fst).pair snd
  | flip p ih =>
    have hp := ih h C H
    exact hp.left.not.pair hp.right
  | fork both p q ip iq =>
    have hp := ip h C H
    have hq := (iq h C H).comp (fst.pair hp.right)
    exact (combine_code both hp.left hq.left).pair hq.right
  | branch c p q ip iq =>
    apply (((test_code c C H).comp fst).branch (ip h C H) (iq h C H)).congr
    intro x
    simp only [Procedure.eval]
    split <;> rfl
  | many f n p ih =>
    exact many_code f n p C H (ih h (callContext C n) (callContext_bound H))
  | path => exact False.elim (h rfl)
  | image n p => exact image_code C H n p
  | vector n count update accept => exact vector_code C H n count update accept

theorem initial_bound : ContextBound initial :=
  ⟨ident,const [],fun _ => Bounded.const 0⟩

theorem lower {e : Engine} (p : Procedure e) (h : e ≠ .path) :
    Realized (fun z : Bits × Bits => (p.eval (initial z.1) z.2).1) :=
  (procedure p h initial initial_bound).left

end Grid.Register.RFinite
