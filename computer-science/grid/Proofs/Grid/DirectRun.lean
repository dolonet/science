import Grid.DirectCommand

/-! Running the classifier from the input and witness bits alone.
The range proof has no computational content. The theorem relates
every control configuration to the costed interpreter. -/
namespace Grid.Physical.Direct
open Finset Succinct SuccinctCost Scan
open ScanDigits (SignedRow signedSum)
open Dispatch (Tree)
variable {d B m t i j k : ℕ} {n : Fin d → ℤ}
variable {X : Finset (Point (Fin d))} {l : List (Raw (Fin d) B)}
variable {D : Tape X l} {F : Book D}
variable {E : Tape (screen n) l}

def state (A : Input B d m t) (b : Engine) (p : Program) (s : List Bool) (k : ℕ) :=
  let q := gen A b ⟨none,none,none,none,none,none⟩ p
  Dispatch.drive (operation A b (solve A)) q k (.enter [],s)

theorem state_eq (P : Wire.Port F) (b : Engine) (p : Program) (s : List Bool) (k : ℕ) :
    state (feed P) b p s k =
      (Fetch.turns P (Fetch.act P b) (Fetch.root D b p) k (.enter [],s) 0).value := by
  let r : Wire.State X l := ⟨none,none,none,none,none,none⟩
  have he : Fetch.code P (Fetch.root D b p) = Dispatch.compile P b r p :=
    Fetch.gen_code P b r p
  have hh := Dispatch.compile_height P b r p
  have hd := (Dispatch.machine (Dispatch.operation P b) _ _ _ hh
    (Dispatch.weight_bound _ hh) s).2
  rw [Fetch.act_eq]
  have hd' : ∀ j, Dispatch.depth (Dispatch.drive (Dispatch.operation P b)
      (Fetch.code P (Fetch.root D b p)) j (.enter [],s)).1 ≤ rank p := by
    rw [he]; exact hd
  rw [(Fetch.turns_spec P _ _ k _ 0 hd').1,he,← drive_map (operation_eq P b),← gen_code]
  rfl

def result (A : Input B d m t) (b : Engine) (p : Program) (s : List Bool) :=
  Dispatch.output (state A b p s (Dispatch.steps A.bits.length (rank p))).1

def run (bits : List Bool) (h : Legal bits) (b : Engine) (p : Program) (s : List Bool) :=
  result (read bits h) b p s

theorem read_result (P : Wire.Port F) (b : Engine) (p : Program) (s : List Bool) :
    run P.bits (legal P) b p s = result (feed P) b p s := by
  let K (z : BookTape.Layout) := z.cells ≤ z.bound ∧ z.terms ≤ z.bound ∧
    (∀ i : Fin z.terms, ∀ u, lengthAt P.bits (some i.val) u ≤ z.bound) ∧
    (∀ i : Fin z.terms, ∀ u j, j < lengthAt P.bits (some i.val) u →
      numberAt P.bits (some i.val) u j < z.cells)
  let eval (z : BookTape.Layout) (h : K z) :=
    result (B:=z.bound) (d:=z.dimension) (m:=z.cells) (t:=z.terms)
      ⟨P.bits,h.1,h.2.1,h.2.2.1,h.2.2.2⟩ b p s
  have he (z w : BookTape.Layout) (hz : K z) (hw : K w) (h : z = w) :
      eval z hz = eval w hw := by subst w; rfl
  exact he (sizes P.bits) ⟨B,l.length,d,X.card,ScanDigits.width X.card⟩ (legal P)
    ⟨D.listing.cells,D.listing.terms,(feed P).lengths,(feed P).valid⟩ (Fetch.read_header _)

theorem run_eq (P : Wire.Port F) (b : Engine) (p : Program) (s : List Bool) :
    run P.bits (legal P) b p s = Fetch.runTape P b p s := by
  rw [read_result,result,state_eq]
  rfl

end Grid.Physical.Direct
