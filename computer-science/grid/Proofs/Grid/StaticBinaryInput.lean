import Grid.StaticChargeSpace
import Grid.GuardRunPolynomial

/-! Feed the header returned by the format checker directly to the
interpreter. The connection to the reference decoder is a proof and
does not entail a second pass in the executable. -/
namespace Grid.Physical.Static.Binary
open Scan Direct Run Charge
open Dispatch (Meter)
open GuardRun (fixedPolicy readScan readScan_value)
open BookTape (Layout)
variable (P : File) (x w : List Bool)

abbrev guard := readScan (fixedPolicy P.limit) x

theorem decoded {z : Layout} (h : (guard P x).value = some z) :
    RectReader.valid P.limit.policy x = true ∧ z = sizes x := by
  rw [guard,readScan_value] at h
  refine ⟨by rw [RectReader.valid,h]; rfl,?_⟩
  obtain ⟨R,he,hr⟩ := RectReader.read_sound h
  rw [he,hr,sizes,RectReader.Presentation.bits,BookTape.readLayout_spec]
  rfl

def LegalAt (x : List Bool) (z : Layout) :=
  z.cells ≤ z.bound ∧ z.terms ≤ z.bound ∧
    (∀ i : Fin z.terms, ∀ u, lengthAt x (some i.val) u ≤ z.bound) ∧
    (∀ i : Fin z.terms, ∀ u j, j < lengthAt x (some i.val) u →
      numberAt x (some i.val) u j < z.cells)

theorem legal_at {z : Layout} (h : (guard P x).value = some z) : LegalAt x z := by
  rw [(decoded P x h).2]
  exact accepts_layout (decoded P x h).1

def fromHeader (z : Layout) (h : LegalAt x z) : Input z.bound z.dimension z.cells z.terms :=
  ⟨x,h.1,h.2.1,h.2.2.1,h.2.2.2⟩

def resume (out : Option Layout) (ho : out = (guard P x).value) : Meter Bool :=
  match out with
  | none => ⟨P.engine.reverse,0⟩
  | some z => compute (fromHeader x z (legal_at P x ho.symm)) P w

def launch := resume P x w (guard P x).value rfl

theorem launch_eq : launch P x w = afterGuard P x w := by
  unfold launch resume afterGuard
  split
  · next _ _ _ h _ =>
      have hn : RectReader.valid P.limit.policy x = false := by
        rw [guard,readScan_value] at h
        rw [RectReader.valid,h]; rfl
      rw [dif_neg (by simp [hn])]
  · next _ _ z _ h _ =>
      obtain ⟨hv,he⟩ := decoded P x h
      rw [dif_pos hv]
      subst z; rfl

def run : Meter Bool :=
  let g := guard P x
  let z := resume P x w g.value rfl
  ⟨z.value,g.visits+1+z.reads⟩

theorem run_eq : (run P x w).value = P.eval x w := by
  change (launch P x w).value = _
  rw [launch_eq,afterGuard_eq]

end Grid.Physical.Static.Binary
