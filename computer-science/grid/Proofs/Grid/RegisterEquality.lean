import Grid.RegisterCoordinate

/-! Exact Boolean result of the coordinate comparison command. -/
namespace Grid.Register
variable {ι κ : Type}
open Physical Physical.Direct Physical.Static
open Scan (Engine Family Side Fold)
variable {l : Limit} {a b : ℕ}

variable {C : Context ι} {x : ι → Document l}
variable {u : ∀ i, Sub a b (x i).m (x i).t}

open ScanDigits (SignedRow)

def same (x : Document l) (y z : Direct.Arg x.m) :=
  ((BookTape.compareBookInput (d:=x.d) x.bits y z).map ScanDigits.Comparison.equal).getD false

theorem same_eq (x : Document l) (y z : Direct.Arg x.m) :
    same x y z = decide (∀ j, axis x (y ++ z.map SignedRow.flip) j = true) := by
  apply Bool.eq_iff_iff.mpr
  rw [same,BookTape.compareBookInput]
  have h : (BookTape.readLayout x.bits).1.dimension = x.d ∧
      (BookTape.readLayout x.bits).1.cells = x.m := ⟨rfl,rfl⟩
  simp only [if_pos h,Option.map_some,Option.getD_some,decide_eq_true_eq]
  rw [ScanDigits.compare]
  have he := axes_eq x (y ++ z.map SignedRow.flip) x.d le_rfl ⟨true,0,0⟩
  simpa only [true_and,Fin.isLt,forall_true_left] using he

theorem same_code (F : Fields l) (h : Bound C x u) (y z : Direct.Arg a) :
    Test C (fun i => same (x i) ((u i).arg y) ((u i).arg z)) := by
  let n i := (x i).d
  let t := y ++ z.map SignedRow.flip
  let p (i : ι) := axis (x i) ((u i).arg t)
  have hc : Test (indexed C n) (fun j => p j.1 j.2) :=
    (subtotal_code F (h.more n) (fun j => j.2) (index C n) false t).eq
      (subtotal_code F (h.more n) (fun j => j.2) (index C n) true t)
  apply (all_code (p:=p) (F.dimension h.linked) hc).congr
  intro i
  simp only [same_eq,p,t,Sub.map_append,Sub.map_flip]

end Grid.Register
