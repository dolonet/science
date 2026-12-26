import Grid.ScanAddress

/-! Interpretation with compact positions. The loop over displacements
can visit a displacement repeatedly. Every occurrence has the same truth
value, hence all-folds and any-folds agree with their set versions. -/
namespace Grid.Scan
open Finset Succinct SuccinctCost
open Isolation (Term)
variable {G : Type} [AddCommGroup G] [DecidableEq G]
variable {X : Finset G} {D : Finset (Term G)}

def Program.exec (r : Frame X D) : Program → Prop
  | .check t b => if b then t.eval r.decode else ¬t.eval r.decode
  | .both p q => exec r p ∧ exec r q
  | .either p q => exec r p ∨ exec r q
  | .cells f p => f.eval univ (fun x => exec {r with x := some x} p)
  | .shifts f p => f.eval univ (fun z => exec {r with z := some z} p)
  | .chooseA p => ∃ a : ↥D, exec {r with a := some a} p
  | .chooseB p => ∃ b : ↥D, exec {r with b := some b} p
  | .rows f s p => f.eval (rowsAt r s) (fun t => exec {r with t := t} p)
  | .inner f s p => f.eval (rowsAt r s) (fun u => exec {r with u := u} p)
  | .compare k family =>
    let (Y,C) := family.eval r.decode
    k.refute Y (force (lookup r.t) ∪ C)

theorem fold_image {α β : Type} [DecidableEq β] (f : Fold) (A : Finset α)
    (g : α → β) (P : β → Prop) :
    f.eval A (fun x => P (g x)) ↔ f.eval (A.image g) P := by
  cases f <;> simp [Fold.eval]

theorem fold_subtype {α : Type} (f : Fold) (A : Finset α) (P : α → Prop) :
    f.eval (univ : Finset ↥A) (fun x => P x.val) ↔ f.eval A P := by
  cases f <;> simp [Fold.eval]

theorem change_a (r : Frame X D) (a : ↥D) :
    Frame.decode {r with a := some a} = r.decode.put .a a.val := by
  unfold State.put Frame.decode
  congr 1
  funext i
  cases i <;> rfl

theorem change_b (r : Frame X D) (b : ↥D) :
    Frame.decode {r with b := some b} = r.decode.put .b b.val := by
  unfold State.put Frame.decode
  congr 1
  funext i
  cases i <;> rfl

theorem change_t (r : Frame X D) (t : Address X D) :
    Frame.decode {r with t := t} = r.decode.put .t (lookup t) := by
  unfold State.put Frame.decode
  congr 1
  funext i
  cases i <;> rfl

theorem change_u (r : Frame X D) (u : Address X D) :
    Frame.decode {r with u := u} = r.decode.put .u (lookup u) := by
  unfold State.put Frame.decode
  congr 1
  funext i
  cases i <;> rfl

theorem execution (r : Frame X D) (p : Program) :
    p.exec r ↔ p.accept r.decode := by
  induction p generalizing r with
  | check _ _ | compare _ _ => rfl
  | both _ _ a b => exact and_congr (a r) (b r)
  | either _ _ a b => exact or_congr (a r) (b r)
  | cells f p ih =>
    simp only [Program.exec,Program.accept,ih]
    exact fold_subtype f X (fun x => p.accept {r.decode with x := x})
  | shifts f p ih =>
    simp only [Program.exec,Program.accept,ih]
    have h := fold_image f univ (@vector G _ X) (fun z => p.accept {r.decode with z := z})
    rw [vectors] at h
    exact h
  | chooseA p ih =>
    simp only [Program.exec,Program.accept,ih,change_a,Subtype.exists,exists_prop]
    rfl
  | chooseB p ih =>
    simp only [Program.exec,Program.accept,ih,change_b,Subtype.exists,exists_prop]
    rfl
  | rows f s p ih =>
    simp only [Program.exec,Program.accept,ih,change_t]
    rw [← lookup_rows r s]
    exact fold_image f (rowsAt r s) lookup (fun t => p.accept (r.decode.put .t t))
  | inner f s p ih =>
    simp only [Program.exec,Program.accept,ih,change_u]
    rw [← lookup_rows r s]
    exact fold_image f (rowsAt r s) lookup (fun u => p.accept (r.decode.put .u u))

end Grid.Scan
