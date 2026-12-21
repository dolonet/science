import DirectMaps
import LowReading
import DirectFixed
import TraceTable

namespace Andreev.Bit

open DG29.TraceControls Andreev.Projection Andreev.Network Andreev.Two

variable {F K Y : Type} [Field F] [Field K] [Algebra F K] [Algebra Bit F]
  [DecidableEq K] [DecidableEq F] [CharP F 2] [Algebra Bit K] [IsScalarTower Bit F K]
  {m s d l r n g : ℕ} {T : Finset K}
  (S : RowSystem F K (PackPoint s d) Y (Fin s) (PackSite d ⊕ Fin s) T)
  (e : BitFrame F m) (big : 2*s < 2^d) (space : d+12 ≤ m)
  (room : 22 * packSlots d + 5 ≤ m)

/-- The first r private positions are switches. The following n positions
carry the actual input. No external parity checks are used. -/
theorem direct_trace (ht : S.TransferProperty l (e.reads (e.embed big space)))
    (C : RawCircuit (r+n) g) (hg : g ≤ s) (cut : r+n ≤ s)
    (Z : Finset K) (hd : Disjoint T Z) {k : ℕ} (hl : 0 < l) (hk : Z.card + l = k+1) :
    ∃ t : TraceTable K (Fin r) n k (fun p x => C.accepted (Fin.append (readPins p) x)),
      t.address = (rightSlot cut).trans (panelAddress S) ∧
      t.switch = (leftSlot cut).trans (panelAddress S) ∧
      (∀ i, t.label i = dataSymbol S (Equiv.refl K) (.inl (rightSlot cut i))
        (fun b : Bool => if b then 1 else 0) Z) ∧
      (∀ j, t.plane j = lowReading S e (by omega) (.inl (leftSlot cut j)) Z) ∧
      t.rows = fixedRows S e big room C hg Z ∧
      ∀ p x (U : Poly K l), S.polyAuxiliary U.val = 0 →
        S.polyFirst U.val = fixedArray e d C hg p x.val →
        ((t.equiv p).symm x).val.val = Andreev.rootProduct Z * U.val := by
  choose a inv read using direct_maps S e big space room ht C hg cut Z hd hl hk
  let pin := fun i : Fin s => i.val < r
  let u := fixedPanel d C hg
  have lab := fun (p : Fin r → Bit) i => direct_label S e big room u pin (pinWord s p) Z hd
    (rightSlot cut i) (rightSlot_free cut i)
  let t : TraceTable K (Fin r) n k (fun p x => C.accepted (Fin.append (readPins p) x)) :=
    { address := (rightSlot cut).trans (panelAddress S)
      switch := (leftSlot cut).trans (panelAddress S)
      separate := by
        intro i j eq
        have h : rightSlot cut i = leftSlot cut j := (panelAddress S).injective eq
        exact rightSlot_free cut i (h.symm ▸ (show (leftSlot cut j).val < r from j.isLt))
      label := fun i => dataSymbol S (Equiv.refl K) (.inl (rightSlot cut i))
        (fun b : Bool => if b then 1 else 0) Z
      distinct := fun i => (lab 0 i).1
      plane := fun j => lowReading S e (by omega) (.inl (leftSlot cut j)) Z
      onto := fun j => lowReading_onto S e _ _ Z hd
      rows := fixedRows S e big room C hg Z
      data := fun p i => (lab p i).2.1
      control := by
        intro p j y
        apply lowReading_row S e _ (.inl (leftSlot cut j)) Z hd
          (e.DirectRule big room u pin (pinWord s p)) (p j) _ y
        intro v w
        have h : pin (leftSlot cut j) := j.isLt
        exact (e.private_pin _ _ _ v w h).trans (by
          rw [pinWord, dif_pos (show (leftSlot cut j).val < r from j.isLt)]
          rfl)
      fixed := by
        intro p q y miss
        refine direct_static S e big room u pin _ _ Z y ?_
        intro j hj
        exact miss ⟨j.val,hj⟩
      equiv := a
      reads := read }
  exact ⟨t,rfl,rfl,fun _ => rfl,fun _ => rfl,rfl,inv⟩

#print axioms direct_trace

end Andreev.Bit
