import Grid.FetchMasks

/-! Reloadable recognition code. The tree in the specification is
used for correctness. The transition function only asks for one
command at a time. -/
namespace Grid.Physical.Fetch
open Finset Succinct SuccinctCost Scan
open ScanDigits (SignedRow signedSum)
variable {d B : ℕ} {n : Fin d → ℤ}
variable {X : Finset (Point (Fin d))} {l : List (Raw (Fin d) B)}
variable {D : Tape X l} {k i j : ℕ}
variable {E : Tape (screen n) l}
variable {b : Engine}
variable {F : Book D}
open Wire Dispatch

def onPairs (D : Tape X l) (f : Fold) (p : Pair X → Node X l) : Node X l :=
  .many f D.listing.cells fun i => .many f D.listing.cells fun j => p (i,j)

def protectedNode (f : Fold) (a p : Node X l) : Node X l :=
  match f with
  | .all => .fork false (.flip a) p
  | .any => .fork true a p

def selectRow (D : Tape X l) (r : State X l) (f : Fold) (s : Source)
    (p : Link X l → Node X l) : Node X l :=
  match s with
  | .input => .terms f D.listing.terms (fun t => p (some (.inl t)))
  | .proposed => onPairs D f (fun z =>
      protectedNode f (permissible D r z) (p (some (.inr (r.a,r.b,z)))))

theorem select_code (P : Port F) (r : State X l) (f : Fold) (s : Source)
    (p : Link X l → Node X l) (q : Link X l → Code X l)
    (h : ∀ t, code P (p t) = q t) :
    code P (selectRow D r f s p) = Dispatch.rows P r f s q := by
  cases s with
  | input => simp only [selectRow,code,h,Dispatch.rows,Dispatch.raw]
  | proposed =>
    rw [selectRow,onPairs,Dispatch.rows,Dispatch.pairs,code]
    congr 1
    funext a
    rw [code]
    congr 1
    funext c
    cases f with
    | all => rw [protectedNode,code,code,shift_code,h,Dispatch.guard]
    | any => rw [protectedNode,code,shift_code,h,Dispatch.guard]

def gen (D : Tape X l) (b : Engine) (r : State X l) : Program → Node X l
  | .check t w => negIf b.reverse (negIf (!w) (ask D r t))
  | .both p q => .fork (!b.reverse) (gen D b r p) (gen D b r q)
  | .either p q => .fork b.reverse (gen D b r p) (gen D b r q)
  | .cells f p => .many (select b f) D.listing.cells
      (fun j => gen D b {r with x := some j} p)
  | .shifts f p => onPairs D (select b f) (fun z => gen D b {r with z := some z} p)
  | .chooseA p => .terms (select b .any) D.listing.terms (fun i => gen D b {r with a := some i} p)
  | .chooseB p => .terms (select b .any) D.listing.terms (fun i => gen D b {r with b := some i} p)
  | .rows f s p => selectRow D r (select b f) s (fun t => gen D b {r with t := t} p)
  | .inner f s p => selectRow D r (select b f) s (fun t => gen D b {r with u := t} p)
  | .compare _ f => .leaf (.check r f)

theorem gen_code (P : Port F) (b : Engine) (r : State X l) (p : Program) :
    code P (gen D b r p) = Dispatch.compile P b r p := by
  induction p generalizing r with
  | check t w => exact negIf_code _ _ _ _ (negIf_code _ _ _ _ (ask_code P r t))
  | rows f s p ih | inner f s p ih =>
    rw [gen,Dispatch.compile]
    apply select_code
    intro u
    exact ih _
  | _ => simp only [gen,Dispatch.compile,onPairs,Dispatch.pairs,Dispatch.raw,code, *]

def root (D : Tape X l) (b : Engine) (p : Program) :=
  gen D b ⟨none,none,none,none,none,none⟩ p

theorem outer_charge (P : Port F) (b : Engine) (p : Program) (s : List Bool)
    (f : Action (Op X l)) (hf : f = operation P b) :
    (issue P f (root D b p) s (rank p)).value =
      (.ret [] (decideBits P b p s).1,(decideBits P b p s).2) ∧
    (issue P f (root D b p) s (rank p)).reads ≤ reloadCap P.bits.length (rank p) ∧
    ∀ t, depth (turns P f (root D b p) t (.enter [],s) 0).value.1 ≤ rank p := by
  have he : code P (root D b p) = Dispatch.start P b p := gen_code _ _ _ _
  have hh : (code P (root D b p)).height ≤ rank p := by rw [he]; exact compile_height _ _ _ _
  have hv : (code P (root D b p)).eval f = decideBits P b p := by
    rw [he,hf]; exact compile_eval _ _ _ _
  obtain ⟨ha,hc⟩ := issue_spec P f (root D b p) s hh
  rw [hv] at ha
  exact ⟨ha,hc⟩

end Grid.Physical.Fetch
