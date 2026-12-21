import DirectSlice
import DirectPolynomial
import DirectLabel
import PanelAddress

namespace Andreev.Bit

open DG29.TraceControls Andreev.Projection Andreev.Network Andreev.Two

variable {F K Y : Type} [Field F] [Field K] [Algebra F K] [Algebra Bit F]
  [DecidableEq K] [DecidableEq F] [CharP F 2]
  {m s d l r n g : ℕ} {T : Finset K}
  (S : RowSystem F K (PackPoint s d) Y (Fin s) (PackSite d ⊕ Fin s) T)
  (e : BitFrame F m) (big : 2*s < 2^d) (space : d+12 ≤ m)
  (room : 22 * packSlots d + 5 ≤ m)

noncomputable def fixedRows (C : RawCircuit (r+n) g) (hg : g ≤ s)
    (Z : Finset K) (p : Fin r → Bit) : K → Set K :=
  Andreev.paddedRow T Z (localLists S id (e.DirectRule big room
    (fixedPanel d C hg) (fun i => i.val < r) (pinWord s p)))

noncomputable def fixedArray (d : ℕ) (C : RawCircuit (r+n) g) (hg : g ≤ s)
    (p : Fin r → Bit) (x : Fin n → Bool) : PackPoint s d → F :=
  e.packArray (jointInput s p x)
    (runRecords (Compact.controls (fixedPanel d C hg)) (jointInput s p x))

theorem direct_maps (ht : S.TransferProperty l (e.reads (e.embed big space)))
    (C : RawCircuit (r+n) g) (hg : g ≤ s) (cut : r+n ≤ s)
    (Z : Finset K) (hd : Disjoint T Z) {k : ℕ} (hl : 0 < l) (hk : Z.card + l = k+1)
    (p : Fin r → Bit) :
    ∃ a : {V : BoundedPolynomial K k // ∀ y, V.val.eval y ∈ fixedRows S e big room C hg Z p y} ≃
        {x // C.accepted (Fin.append (readPins p) x)},
      (∀ x (U : Poly K l), S.polyAuxiliary U.val = 0 →
        S.polyFirst U.val = fixedArray e d C hg p x.val →
        (a.symm x).val.val = Andreev.rootProduct Z * U.val) ∧
      ∀ V i, V.val.val.eval (panelAddress S (rightSlot cut i)) =
        dataSymbol S (Equiv.refl K) (.inl (rightSlot cut i))
          (fun b : Bool => if b then 1 else 0) Z ((a V).val i) := by
  obtain ⟨b, inv, read⟩ := direct_polynomial S e big space room ht (fixedPanel d C hg)
    (fun j => j.val < r) (pinWord s p) Z hd hl hk
  obtain ⟨a, take, put⟩ := direct_slice big C hg cut p
  refine ⟨b.trans a, ?_, ?_⟩
  · intro x U aux first
    apply inv (a.symm x) U aux
    rw [put]
    exact first
  · intro V i
    have digit := (take (b V) i).trans (congrFun (read V) (rightSlot cut i))
    refine Eq.trans ?_ (congrArg (dataSymbol S (Equiv.refl K) (.inl (rightSlot cut i))
      (fun t : Bool => if t then 1 else 0) Z) digit.symm)
    exact (direct_label S e big room (fixedPanel d C hg) (fun j => j.val < r)
      (pinWord s p) Z hd _ (rightSlot_free cut i)).2.2 _ (V.property _)

#print axioms fixedRows
#print axioms fixedArray
#print axioms direct_maps

end Andreev.Bit
