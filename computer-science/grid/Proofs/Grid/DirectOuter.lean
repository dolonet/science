import Grid.DirectAsk

/-! Generating the control using only numeric input fields. -/
namespace Grid.Physical.Direct
open Finset Succinct SuccinctCost Scan
open ScanDigits (SignedRow signedSum)
open Dispatch (Tree)
variable {d B m t i j k : ℕ} {n : Fin d → ℤ}
variable {X : Finset (Point (Fin d))} {l : List (Raw (Fin d) B)}
variable {D : Tape X l} {F : Book D}
variable {E : Tape (screen n) l}

def gen (A : Input B d m t) (b : Engine) (r : State m t) : Program → Code B m t
  | .check v w => inv b.reverse (inv (!w) (ask A r v))
  | .both p q => .fork (!b.reverse) (gen A b r p) (gen A b r q)
  | .either p q => .fork b.reverse (gen A b r p) (gen A b r q)
  | .cells f p => .many (select b f) A.cells (fun j => gen A b {r with x := some j} p)
  | .shifts f p => pairs A (select b f) (fun z => gen A b {r with z := some z} p)
  | .chooseA p => raw A (select b .any) (fun i => gen A b {r with a := some i} p)
  | .chooseB p => raw A (select b .any) (fun i => gen A b {r with b := some i} p)
  | .rows f s p => selectRow A r (select b f) s (fun a => gen A b {r with u := a} p)
  | .inner f s p => selectRow A r (select b f) s (fun a => gen A b {r with v := a} p)
  | .compare _ f => .leaf (.check r f)

theorem gen_code (P : Wire.Port F) (b : Engine) (r : Wire.State X l) (p : Program) :
    gen (feed P) b (erase r) p = relabel token (Dispatch.compile P b r p) := by
  induction p generalizing r with
  | check v w => rw [gen,ask_code,inv_code,inv_code]; rfl
  | both _ _ a c | either _ _ a c => rw [gen,a,c]; rfl
  | cells _ _ ih =>
    rw [gen,Dispatch.compile,relabel]
    apply congrArg (Tree.many _ D.listing.cells)
    funext j
    exact ih {r with x := some j}
  | shifts _ _ ih =>
    rw [gen,Dispatch.compile]
    exact pairs_code P _ _ _ (fun z => ih {r with z := some z})
  | chooseA _ ih =>
    rw [gen,Dispatch.compile]
    exact raw_code P _ _ _ (fun a => ih {r with a := some a})
  | chooseB _ ih =>
    rw [gen,Dispatch.compile]
    exact raw_code P _ _ _ (fun a => ih {r with b := some a})
  | rows _ _ _ ih =>
    rw [gen,Dispatch.compile]
    exact select_code P r _ _ _ _ (fun a => ih {r with t := a})
  | inner _ _ _ ih =>
    rw [gen,Dispatch.compile]
    exact select_code P r _ _ _ _ (fun a => ih {r with u := a})
  | compare _ _ => rfl

end Grid.Physical.Direct
