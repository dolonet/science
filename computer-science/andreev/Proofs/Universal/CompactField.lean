import CompactCompiler
import CompactRecord

namespace Andreev.Bit.Compact

open DG29.TraceControls Andreev.Bit.BitFrame

variable {F : Type} [Field F] [Algebra Bit F] {m s d : ℕ}

def bools (p : Tap s d → Bit) : Program s d := fun j => scalarBit.symm (p j)

noncomputable def controls (p : Tap s d → Bit) : Panel d := panel (bools p)

variable (e : BitFrame F m) (h : 22 * packSlots d + 5 ≤ m)

noncomputable def projected (w : PackPoint s d → F) : Tap s d → Bit :=
  fun j => e.coord (w (blockPoint s d (dest s d j).1)) (index h (dest s d j).2)

private theorem high_index (c : (Fin (packSlots d) × Fin 6) ⊕ (Bool × Bool)) :
    2 * (signalNumber d).size < (index h (.inr (.inr c))).val := by
  change _ < ((wireNumber d).rank (.inr (.inr c))).val
  simp only [wireNumber,Numbering.rank_inr,signal_width]
  change 2*(8*packSlots d) < 2*(packSlots d*4*2)+(1+_)
  omega

theorem segments_feed (z : Records d) (x : Fin s → Bool) (a : PackSite d) (i : Wire d) :
    scalarBit.symm (e.coord (e.segments (recordDigits (z (a.next false)))
      (recordDigits (z (a.next true))) (privateInput x a)) (index h i)) =
      feed z x a i := by
  have fit : 2 * (signalNumber d).size + 1 ≤ m := by rw [signal_width]; omega
  apply scalarBit.injective
  simp only [Equiv.apply_symm_apply]
  rcases i with ⟨b,q,t⟩ | i | c
  · simp only [feed, signalPanel_child]
    have pos : (index h (.inl (b,q,t))).val =
        (if b then 8 * packSlots d else 0) + ((signalNumber d).rank (q,t)).val := by
      change ((wireNumber d).rank (.inl (b,q,t))).val = _
      simpa only [wireNumber,panelNumber,Numbering.rank_inl] using signal_rank_child d b q t
    cases b
    · have eq : index h (.inl (false,q,t)) =
          ⟨((signalNumber d).rank (q,t)).val, by
            have := ((signalNumber d).rank (q,t)).isLt
            omega⟩ := Fin.ext (by simpa using pos)
      rw [eq, e.segments_low fit]
      simp only [recordDigits, Numbering.rank, Equiv.apply_symm_apply]
    · have eq : index h (.inl (true,q,t)) =
          ⟨(signalNumber d).size + ((signalNumber d).rank (q,t)).val, by
            have := ((signalNumber d).rank (q,t)).isLt
            omega⟩ := Fin.ext (by simpa [signal_width] using pos)
      rw [eq, e.segments_mid fit]
      simp only [recordDigits, Numbering.rank, Equiv.apply_symm_apply]
  · have eq : index h (.inr (.inl i)) =
        ⟨2 * (signalNumber d).size, by omega⟩ := by
      apply Fin.ext
      change ((wireNumber d).rank (.inr (.inl i))).val = _
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      simpa only [wireNumber,panelNumber,Numbering.rank_inr,Numbering.rank_inl,signal_width,
        ← Nat.mul_assoc, show 2 * 8 = 16 from rfl, Nat.mul_comm (packSlots d) 16] using panelNumber_rank_input d
    rw [eq, e.segments_last fit]
    rfl
  · rw [e.segments_high fit _ _ _ _ (high_index h c)]
    rfl

theorem read_feed [DecidableEq F] [CharP F 2] (big : 2*s < 2^d)
    (space : d+12 ≤ m) (z : Records d) (x : Fin s → Bool)
    (a : PackSite d) (i : Wire d) :
    scalarBit.symm (e.coord (e.reads (e.embed big space) (e.packArray x z)
       (blockPoint s d a)) (index h i)) = feed z x a i := by
  rw [(e.reads_spec big space (e.packArray x z)).2.2 a,e.private_pack big]
  convert segments_feed e h z x a i using 3
  simp only [BitFrame.segments,blockPoint,BitFrame.packArray,BitFrame.recordField,signal_width]
  congr 3
  ring

theorem shifted [DecidableEq F] [CharP F 2] (big : 2*s < 2^d)
    (space : d+12 ≤ m) (z : Records d) (x : Fin s → Bool) (u : Tap s d → Bit) :
    bools (projected e h (e.reads (e.embed big space) (e.packArray x z)) + u) =
      combine z x (bools u) := by
  funext j
  simp only [bools,Pi.add_apply,projected,bit_xor,combine,read_feed e h big space]

#print axioms segments_feed
#print axioms read_feed
#print axioms shifted

end Andreev.Bit.Compact
