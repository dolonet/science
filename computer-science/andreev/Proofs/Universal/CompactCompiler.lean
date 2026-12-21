import CompactControls
import CompactObserved
import SwapTarget

namespace Andreev.Bit.Compact

open Andreev.Network Andreev.Unroll

variable {s d n m : ℕ}

noncomputable def accepts (big : 2*s < 2^d) (p : Program s d) (x : Fin s → Bool) : Prop :=
  ((panel p).program s).accepts big x

/-- All settings give linear-size specializations, including settings that
are not in the compiler image. -/
theorem small :
    ∃ B : ℕ, ∀ {s d : ℕ}, 2 ≤ s → ∀ big : 2*s < 2^d, 2^d ≤ 6*s →
      ∀ p : Program s d, ∃ m ≤ B*s, ∃ c : RawCircuit s m,
        ∀ x, c.accepted x ↔ accepts big p x := by
  obtain ⟨B,h⟩ := fixed_setting_linear
  exact ⟨B,fun {_ _} hs big low p => h hs big low ((panel p).program _)⟩

theorem compiler (C : RawCircuit n m) (hm : m ≤ s) (hn : n ≤ s)
    (big : 2*s < 2^d) (x : Fin s → Bool) :
    accepts big (compile d C hm big) x ↔
      C.accepted (fun a => x (Fin.castLE hn a)) ∧ ∀ a : Fin s, n ≤ a.val → x a = false := by
  unfold accepts compile
  apply swap_directProgram_correct C hm hn big
  · intro h ht v vt j
    simp only [Panel.program,dif_pos (And.intro ht vt)]
    cases h
    · exact read_leaf big _ _ _ _ vt j
    · exact read_return big _ _ _ _ ht vt j
  · intro h ht v vt b j
    simp only [Panel.program,dif_pos (show h+1 ≤ d ∧ v < 2^(d-(h+1)) from ⟨ht,vt⟩)]
    exact read_send big _ _ _ _ ht vt b j
  · intro h v b j
    simp only [Panel.program]
    split
    · rw [read_mask big]
      rfl
    · rfl
  · intro h v b j
    simp only [Panel.program]
    split
    · rw [read_mask big]
      rfl
    · rfl
  · intro r hr hr'
    let i : Fin (s+1) := ⟨r-s,by omega⟩
    have eq : r = s+i.val := by dsimp [i]; omega
    rw [eq]
    funext a b
    rw [panel_gate big,write_op]
  · intro r hr h
    exact funext fun a => funext (panel_tail big _ hr h a)
  · intro i
    rw [panel_pad big,write_pad]
  · intro i
    rw [panel_flip big,write_flip]

theorem unique_records (big : 2*s < 2^d) (p : Program s d) (x : Fin s → Bool) :
    (∃! z : Records d, ∀ a, SiteRule big a (z a) (panel (combine z x p) a)) ↔
      accepts big p x := by
  simp only [ExistsUnique,local_tests]
  exact ⟨fun ⟨_,h,_⟩ => h.2, fun h => ⟨_,⟨rfl,h⟩,fun _ h => h.1⟩⟩

#print axioms small
#print axioms compiler
#print axioms unique_records

end Andreev.Bit.Compact
