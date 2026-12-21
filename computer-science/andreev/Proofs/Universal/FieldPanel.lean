import FieldArray
import FrameSegments

namespace Andreev.Bit

open DG29.TraceControls

variable {F : Type} [Field F] [Algebra Bit F] {m s d : ℕ}

def viewIndex (room : 32 * packSlots d + 5 ≤ m) : PanelBit d ↪ Fin m :=
  (panelNumber d).elem.symm.toEmbedding.trans
    (Fin.castLEEmb ((panel_width d).le.trans room))

theorem viewIndex_val (room : 32 * packSlots d + 5 ≤ m) (i : PanelBit d) :
    (viewIndex room i).val = ((panelNumber d).rank i).val := rfl

namespace BitFrame

variable (e : BitFrame F m)

noncomputable def panelRead (room : 32 * packSlots d + 5 ≤ m) (w : F) : SiteView d :=
  fun i => scalarBit.symm (e.coord w (viewIndex room i))

theorem segments_view (room : 32 * packSlots d + 5 ≤ m)
    (z : Records d) (x : Fin s → Bool) (a : PackSite d) :
    e.panelRead room (e.segments (recordDigits (z (a.next false)))
      (recordDigits (z (a.next true))) (privateInput x a)) = signalPanel z x a := by
  have fit : 2 * (signalNumber d).size + 1 ≤ m := by rw [signal_width]; omega
  funext i
  apply scalarBit.injective
  simp only [panelRead, Equiv.apply_symm_apply]
  rcases i with ⟨b,q,t⟩ | i | c
  · rw [signalPanel_child]
    have pos := signal_rank_child d b q t
    cases b
    · have eq : viewIndex room (.inl (false,q,t)) =
          ⟨((signalNumber d).rank (q,t)).val, by
            have := ((signalNumber d).rank (q,t)).isLt
            omega⟩ := Fin.ext (by rw [viewIndex_val]; simpa using pos)
      rw [eq, e.segments_low fit]
      simp only [recordDigits, Numbering.rank, Equiv.apply_symm_apply]
    · have eq : viewIndex room (.inl (true,q,t)) =
          ⟨(signalNumber d).size + ((signalNumber d).rank (q,t)).val, by
            have := ((signalNumber d).rank (q,t)).isLt
            omega⟩ := Fin.ext (by rw [viewIndex_val]; simpa [signal_width] using pos)
      rw [eq, e.segments_mid fit]
      simp only [recordDigits, Numbering.rank, Equiv.apply_symm_apply]
  · have eq : viewIndex room (.inr (.inl i)) =
        ⟨2 * (signalNumber d).size, by omega⟩ := by
      have hi : i = 0 := Subsingleton.elim _ _
      apply Fin.ext
      rw [viewIndex_val, hi, panelNumber_rank_input]
      simp only [Fin.val_mk, signal_width]
      omega
    rw [eq, e.segments_last fit]
    rfl
  · rw [e.segments_high fit]
    · rfl
    · rw [viewIndex_val, signal_width]
      have := panelNumber_rank_high d c
      omega

theorem reads_view [DecidableEq F] [CharP F 2] (big : 2*s < 2^d)
    (space : d+12 ≤ m) (room : 32 * packSlots d + 5 ≤ m)
    (z : Records d) (x : Fin s → Bool) (a : PackSite d) :
    e.panelRead room (e.reads (e.embed big space) (e.packArray x z) (blockPoint s d a)) =
      signalPanel z x a := by
  rw [(e.reads_spec big space (e.packArray x z)).2.2 a, e.private_pack big]
  convert e.segments_view room z x a using 2
  simp only [segments, blockPoint, packArray, recordField, signal_width]
  congr 3
  ring

end BitFrame

#print axioms viewIndex_val
#print axioms BitFrame.segments_view
#print axioms BitFrame.reads_view

end Andreev.Bit
