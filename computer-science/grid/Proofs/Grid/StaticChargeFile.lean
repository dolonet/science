import Grid.StaticChargePolynomial

/-! Entry on arbitrary strings. The charge here begins immediately
after the format check, including at a rejected word. -/
namespace Grid.Physical.Static.Charge
open Scan Direct Run
open Dispatch (Mark Stack Meter Machine)
variable {a b c e g h m t B d : ℕ}
variable (A : Input B d m t)

open SuccinctCost

theorem read_true {X : Finset (Point (Fin d))} {l : List (Raw (Fin d) B)}
    {D : Tape X l} {F : Book D} (P : Wire.Port F) : TrueInput (read P.bits (legal P)) := by
  let K (z : BookTape.Layout) := z.cells ≤ z.bound ∧ z.terms ≤ z.bound ∧
    (∀ i : Fin z.terms, ∀ u, lengthAt P.bits (some i.val) u ≤ z.bound) ∧
    (∀ i : Fin z.terms, ∀ u j, j < lengthAt P.bits (some i.val) u →
      numberAt P.bits (some i.val) u j < z.cells)
  let T (z : BookTape.Layout) (h : K z) :=
    TrueInput (B:=z.bound) (d:=z.dimension) (m:=z.cells) (t:=z.terms)
      ⟨P.bits,h.1,h.2.1,h.2.2.1,h.2.2.2⟩
  have he (z w : BookTape.Layout) (hz : K z) (hw : K w) (h : z = w) :
      T z hz = T w hw := by subst w; rfl
  exact (he (sizes P.bits) ⟨B,l.length,d,X.card,ScanDigits.width X.card⟩ (legal P)
    ⟨D.listing.cells,D.listing.terms,(feed P).lengths,(feed P).valid⟩
    (Fetch.read_header _)).mpr (true_input P)

theorem read_valid {r : Recognize.Policy} {bits : List Bool}
    (h : RectReader.valid r bits = true) : TrueInput (read bits (accepts_layout h)) := by
  obtain ⟨_,_,_,_,_,F,_,_,he,_⟩ := (RectReader.exact_port r bits).mp h
  exact read_true (F:=F) ⟨bits,he⟩

def afterGuard (P : File) (bits w : List Bool) : Meter Bool :=
  if h : RectReader.valid P.limit.policy bits then
    compute (read bits (accepts_layout h)) P w
  else ⟨P.engine.reverse,0⟩

theorem afterGuard_eq (P : File) (bits w : List Bool) :
    (afterGuard P bits w).value = P.eval bits w := by
  unfold afterGuard File.eval
  split
  · simp only [compute,prefix_eq]; rfl
  · rfl

theorem afterGuard_bound (P : File) (bits w : List Bool) :
    (afterGuard P bits w).reads ≤ computeBound bits.length P := by
  unfold afterGuard
  split
  · rename_i h; exact compute_bound _ (read_valid h) P w
  · exact Nat.zero_le _

end Grid.Physical.Static.Charge
