import Grid.PhysicalProbe

/-! A continuation receives an address expression of known maximum
length. This includes points moved beyond the screen boundary. -/
namespace Grid.Physical
open Finset Succinct SuccinctCost Scan
open ScanDigits (SignedRow signedSum)
variable {d B : ℕ} {n : Fin d → ℤ}
variable {X : Finset (Point (Fin d))} {l : List (Raw (Fin d) B)}
variable {D : Tape X l} {k i j : ℕ}

def arity : Mask → ℕ
  | .window | .field _ _ => 3
  | .union A C => max (arity A) (arity C)
  | .inter A _ | .minus A _ => arity A
  | .move A _ => arity A + 2

def visitGrade (i : ℕ) : Mask → ℕ
  | .window | .field _ _ => i+1
  | .union A C => max (visitGrade i A) (visitGrade i C)+1
  | .inter A C => visitGrade (max (probeGrade (arity A) C+2) (i+1)+2) A
  | .minus A C => visitGrade (max (probeGrade (arity A) C+1) (i+1)+2) A
  | .move A _ => visitGrade i A

def visit (F : Book D) (r : Reg X l) :
    {i : ℕ} → (A : Mask) → (Arg X (arity A) → Plan X B i) → Plan X B (visitGrade i A)
  | _, .window, p => scanWindow D p
  | _, .field j s, p => scanField F (r.get j) s p
  | _, .union A C, p =>
    .both (visit F r A (fun x => p (x.raise (le_max_left _ _))))
      (visit F r C (fun x => p (x.raise (le_max_right _ _))))
  | _, .inter A C, p =>
    visit F r A (fun x => alt (.flip (probe F r x C)) (p x))
  | _, .minus A C, p => visit F r A (fun x => alt (probe F r x C) (p x))
  | _, .move A f, p => visit F r A (fun x => p (x.add (direction D r f)))

variable {E : Tape (screen n) l}

theorem visit_spec (hn : ∀ i, 1 ≤ n i) (F : Book E) (r : Reg (screen n) l)
    (A : Mask) (p : Arg (screen n) (arity A) → Plan (screen n) B i)
    (P : Point (Fin d) → Prop) (hp : ∀ a, (p a).answer E = true ↔ P (denote E a.val)) :
    (visit F r A p).answer E = true ↔ ∀ x ∈ A.eval r.frame.decode, P x := by
  induction A generalizing i P with
  | window => exact window_plan E p P hp
  | field j s =>
    rw [visit,field_plan _ _ _ p P hp,get_unpack,register_at]
    cases s <;> rfl
  | union A C a b =>
    rw [visit,Plan.answer,Bool.and_eq_true,Mask.eval,forall_mem_union]
    exact and_congr (a _ P (fun x => hp _)) (b _ P (fun x => hp _))
  | inter A C a _ =>
    rw [visit,Mask.eval]
    simp only [mem_inter,and_imp]
    apply a _ (fun x => x ∈ C.eval r.frame.decode → P x)
    intro x
    rw [alt_hit,Plan.answer,bnot_true,probe_spec hn,hp,or_iff_not_imp_left,not_not]
  | minus A C a _ =>
    rw [visit,Mask.eval]
    simp only [mem_sdiff,and_imp]
    apply a _ (fun x => x ∉ C.eval r.frame.decode → P x)
    intro x
    rw [alt_hit,probe_spec hn,hp,or_iff_not_imp_left]
  | move A f ih =>
    rw [visit,Mask.eval,shift,image_forall]
    apply ih _ (fun x => P (x + if f then r.frame.decode.z else -r.frame.decode.z))
    intro x
    simp [hp,Arg.add]

end Grid.Physical
