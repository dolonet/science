import Grid.WireChoices

/-! Local binary transcripts. Soundness accepts an arbitrary suffix,
including the empty one. A complete block always has the stated length. -/
namespace Grid.Physical.Wire
open Finset Succinct SuccinctCost Scan
open ScanDigits (SignedRow signedSum)
variable {d B : ℕ} {n : Fin d → ℤ}
variable {X : Finset (Point (Fin d))} {l : List (Raw (Fin d) B)}
variable {D : Tape X l} {k i j : ℕ}
variable {E : Tape (screen n) l}
variable {b : Engine}
variable {F : Book D}
open ScanDigits (encode decode encode_length decode_encode)

def walkRequest (w : IndexedWalkChecks X) : ReaderStep Bool :=
  fun s =>
    let k := 2*w.fuel.val+3
    let a := walkBits w k w.initial s
    (IndexedWalkChecks.accepted a.1,a.2.drop (span X*(4*X.card+3-k)))

theorem walk_exact (w : IndexedWalkChecks X) (v : Bool)
    (h : ReaderStep.Exact (pathBlock w) v (4*X.card+3)) :
    ReaderStep.Exact (walkRequest w) v (span X*(4*X.card+3)) := by
  let k := 2*w.fuel.val+3
  have hk : k ≤ 4*X.card+3 := by dsimp [k]; have := w.fuel.isLt; omega
  obtain ⟨hs,t,ht,hc⟩ := h
  constructor
  · intro s hv
    obtain ⟨u,hu,he⟩ := walkBits_sound w k w.initial s
    apply hs u
    rw [pathBlock_eq]
    change IndexedWalkChecks.accepted (w.run w.initial (u.take k)) = true
    rw [← hu,List.take_length]
    change IndexedWalkChecks.accepted (walkBits w k w.initial s).1 = true at hv
    rwa [he] at hv
  · let u := t.take k
    have hu : u.length = k := by simp [u,ht,min_eq_left hk]
    have ha : IndexedWalkChecks.accepted (w.run w.initial u) = v := by
      have hh := congrArg Prod.fst (hc [])
      rw [List.append_nil,pathBlock_eq] at hh
      exact hh
    let pad := List.replicate (span X*(4*X.card+3-k)) false
    have hp : pad.length = span X*(4*X.card+3-k) := List.length_replicate ..
    refine ⟨packChoices X u ++ pad,?_,fun s => ?_⟩
    · rw [List.length_append,pack_length,hu,hp,← mul_add,Nat.add_sub_of_le hk]
    · have he := walkBits_complete w w.initial u (pad++s)
      rw [hu] at he
      have hd := List.drop_left pad s
      rw [hp] at hd
      rw [List.append_assoc]
      change (IndexedWalkChecks.accepted (walkBits w k w.initial _).1,
        (walkBits w k w.initial _).2.drop (span X*(4*X.card+3-k))) = _
      rw [he]
      exact Prod.ext ha hd

def bitCount (X : Finset (Point (Fin d))) : Engine → ℕ
  | .plain | .horn _ => 0
  | .path => span X * (4*X.card+3)
  | .counterexample => X.card

def oracle (F : Book D) (r : Reg X l) (f : Family) (b : Engine) : ReaderStep Bool :=
  match b with
  | .plain => ReaderStep.bit false
  | .horn k => ReaderStep.bit (!(hornRun F r f k).1)
  | .path => walkRequest (indexMachine F r f)
  | .counterexample => imageBlock F r f

theorem oracle_exact (hn : ∀ i, 1 ≤ n i) (F : Book E) (r : Reg (screen n) l) (f : Family)
    (b : Engine) (v : Bool) (h : v = true ↔ checker r.frame f b) :
    ReaderStep.Exact (oracle F r f b) v (bitCount (screen n) b) := by
  have hh := request_exact hn F r f b v h
  cases b with
  | path => exact walk_exact _ _ hh
  | counterexample => exact hh
  | plain =>
    have hv : v = false := Bool.eq_iff_iff.mpr (by simpa [checker] using h)
    rw [hv]; exact ReaderStep.exact_bit _
  | horn k =>
    have hv : v = !(hornRun F r f k).1 := by
      rw [(horn_spec hn F r f k).1]
      exact Bool.eq_iff_iff.mpr (by simpa [checker] using h)
    rw [hv]; exact ReaderStep.exact_bit _

end Grid.Physical.Wire
