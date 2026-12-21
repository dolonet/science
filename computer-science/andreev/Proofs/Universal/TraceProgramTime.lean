import PanelControls
import PanelTargets
import ShiftProgram
import ProgramShift

namespace Andreev.Bit

open Andreev.Two Andreev.Two.Affine DG29.TraceControls

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {F K : I → Type} [∀ i, Field (F i)] [∀ i, Field (K i)]
  [∀ i, Algebra (F i) (K i)] [∀ i, Fintype (F i)] [∀ i, Fintype (K i)]
  [∀ i, DecidableEq (K i)] [∀ i, DecidableEq (F i)]
  [∀ i, CharP (F i) 2] [∀ i, Algebra Bit (F i)]
  {f : ∀ i, Numbering (F i)} {k : ∀ i, Numbering (K i)}
  {q : ∀ i, SquareField (F i) (K i)}
  {m s d : I → ℕ} {e : ∀ i, BitFrame (F i) (m i)} {num : Numbering Bit}
  [∀ i, CharP (K i) 2] [∀ i, Algebra Bit (K i)] [∀ i, IsScalarTower Bit (F i) (K i)]
  {hK : ∀ i, Fintype.card (K i) = 2 ^ (2 * m i)}
  {T : ∀ i, Finset (K i)} {Y : I → Type} [∀ i, Fintype (Y i)] {z : ∀ i, Numbering (Y i)}
  {S : ∀ i, RowSystem (F i) (K i) (PackPoint (s i) (d i)) (Y i) (Fin (s i))
    (PackSite (d i) ⊕ Fin (s i)) (T i)}
  {big : ∀ i, 2 * s i < 2 ^ d i} {space : ∀ i, d i + 12 ≤ m i}
  {room : ∀ i, 32 * packSlots (d i) + 5 ≤ m i}
  {c : ∀ i, ControlData (S i) (panelLength (s i) (d i)) (hK i)
    ((e i).reads ((e i).embed (big i) (space i))) (e i).coord (panelEmbedding (s i) (room i))}
  {cap : I → ℕ}

open Andreev.Network Andreev.Unroll

theorem ControlTime.compileTrace
    (ct : ControlTime x k (fun i => panelCoordNumber (d i)) num c)
    (ks : SizeTime x k) (layout : LayoutTime x s d)
    {n g : I → ℕ} {C : ∀ i, RawCircuit (n i) (g i)}
    (circuit : WordTime x (fun i => circuitWord (C i))) (hg : ∀ i, g i ≤ s i) :
    MapTime x (fun i => switchNumber (k i) (c i).switches) (fun _ => num)
      (fun i => (c i).shift.symm (fromPanel (writePanel (compileBits (d i) (C i) (hg i))))) := by
  apply ct.inverse ks layout.panelCoordSize
  change MapTime x (fun i => (siteNumber (d i)).prod (panelNumber (d i))) (fun _ => num)
    (fun i => panelTarget (compileBits (d i) (C i) (hg i)))
  exact layout.compilePanel num circuit hg

theorem ControlTime.traceCorrect
    (ct : ControlTime x k (fun i => panelCoordNumber (d i)) num c)
    (ks : SizeTime x k) (layout : LayoutTime x s d)
    {n g : I → ℕ} {C : ∀ i, RawCircuit (n i) (g i)}
    (circuit : WordTime x (fun i => circuitWord (C i))) (hg : ∀ i, g i ≤ s i) :
    let program (i : I) := (c i).shift.symm (fromPanel (writePanel (compileBits (d i) (C i) (hg i))))
    MapTime x (fun i => switchNumber (k i) (c i).switches) (fun _ => num) program ∧
      ∃ hn : ∀ i, n i ≤ s i, ∀ i (w : Fin (s i) → Bool),
        panelAccepts (big i) (c i).shift (program i) w ↔
          (C i).accepted (fun a => w (Fin.castLE (hn i) a)) ∧
            ∀ a : Fin (s i), n i ≤ a.val → w a = false := by
  refine ⟨ct.compileTrace ks layout circuit hg, ?_⟩
  have hn (i : I) : n i ≤ s i := by
    have inj : Function.Injective (C i).input := by
      intro a b hab
      have h := (C i).input_node a
      rw [hab, (C i).input_node b] at h
      cases h
      rfl
    have hcard := Fintype.card_le_of_injective (C i).input inj
    rw [Fintype.card_fin, Fintype.card_fin] at hcard
    exact hcard.trans (hg i)
  exact ⟨hn, fun i w => panel_compile_correct (c i).shift (C i) (hg i) (hn i) (big i) w⟩

end Andreev.Bit

#print axioms Andreev.Bit.ControlTime.compileTrace
#print axioms Andreev.Bit.ControlTime.traceCorrect
