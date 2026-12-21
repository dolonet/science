import MarkedFeed
import MarkedPaths
import GateColors

namespace Andreev.Marked

open Andreev.Network DG285.Gates

variable {V E I : Type} [Fintype E] (H : Graph V E I)

/-- One NAND per edge and a chain of ANDs with initial value true. -/
noncomputable def device := wiring (feed H.src H.dst)

theorem device_minor :
    Nonempty (Model H (device H).src (device H).dst (3*Fintype.card E)) :=
  nand_model H (feed H.src H.dst) Sum.inl_injective ⟨Sum.inl,Sum.inl_injective⟩
    (fun _ => rfl) (fun _ => rfl)

/-- Count vertices and comparisons, including the reference triangle. -/
def size {B T J : Type} [Fintype B] [Fintype T] (_ : Graph B T J) : ℕ :=
  Fintype.card B + Fintype.card T

theorem device_size [Fintype V] :
    size (device H) = 9 + 4*Fintype.card V + 54*Fintype.card E := by
  simp only [size, Vert, Edges, FeedWire, FeedGate, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_fin]
  omega

theorem device_read :
    ∃ e : {f // (device H).Passes f} ≃
        {b : V → Bool // ∀ a, nand (b (H.src a)) (b (H.dst a)) = true},
      ∀ f i, (device H).hit f.val ((device H).data i) = (e f).val i := by
  let N := feed H.src H.dst
  let p := (Equiv.refl _).subtypeEquiv (p := (wiring N).Passes) (q := Proper N)
    (wiring_passes N)
  obtain ⟨e,he,_⟩ := proper_equiv_full N
  refine ⟨(p.trans e).trans (feedEquiv H.src H.dst), ?_⟩
  intro f i
  have h0 := (p f).property.1 0
  have hx := he (p f) (N.input i)
  change f.val (.inl 0) = (↑(0 : Fin 3).val : ZMod 3) at h0
  change f.val (.inr (.inl _)) = bit ((e (p f)).val (N.input i)) at hx
  change decide (f.val (.inr (.inl (N.input i))) ≠ f.val (.inl 0)) = (e (p f)).val (N.input i)
  rw [h0,hx]
  cases (e (p f)).val (N.input i) <;> decide

#print axioms device_minor
#print axioms device_size
#print axioms device_read

end Andreev.Marked
