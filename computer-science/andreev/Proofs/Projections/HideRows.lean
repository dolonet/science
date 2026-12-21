import TraceControlsRows

namespace Andreev.Two

open DG29.TraceControls

variable {F K X H Y D R : Type} [Field F] [Field K] [Algebra F K] {T : Finset K}
  (S : RowSystem F K (X ⊕ H) Y D (R ⊕ H) T) (e : D ⊕ R ≃ X)

private noncomputable def readingDifference (r : K ≃ₗ[F] F × F) : K →ₗ[F] F :=
  ((LinearMap.fst F F F) - (LinearMap.snd F F F)).comp r.toLinearMap

private theorem readingDifference_nonzero (r : K ≃ₗ[F] F × F) :
    readingDifference r ≠ 0 := by
  intro h
  have hval := LinearMap.congr_fun h (r.symm (1, 0))
  simp [readingDifference] at hval

/-- Turn each hidden site into the auxiliary check that its two readings agree. -/
noncomputable def hideRows : RowSystem F K X (H ⊕ Y) D R T where
  address := (Equiv.sumAssoc X H Y).symm.trans S.address
  site := e
  readings i := S.readings (.inl i)
  auxiliary := Sum.elim (fun j => readingDifference (S.readings (.inr j))) S.auxiliary
  auxiliary_nonzero := fun
    | .inl j => readingDifference_nonzero (S.readings (.inr j))
    | .inr y => S.auxiliary_nonzero y

theorem hide_site : (hideRows S e).site = e := rfl

theorem hide_first (Z : Polynomial K) (i : X) :
    (hideRows S e).polyFirst Z i = S.polyFirst Z (.inl i) := rfl

theorem hide_second (Z : Polynomial K) (i : X) :
    (hideRows S e).polySecond Z i = S.polySecond Z (.inl i) := rfl

private theorem hide_auxiliary (Z : Polynomial K) :
    (hideRows S e).polyAuxiliary Z = 0 ↔
      S.polyAuxiliary Z = 0 ∧ ∀ j, S.polyFirst Z (.inr j) = S.polySecond Z (.inr j) := by
  constructor
  · intro h
    exact ⟨funext (fun y => congrFun h (.inr y)),
      fun j => sub_eq_zero.mp (congrFun h (.inl j))⟩
  · rintro ⟨haux, heq⟩
    funext j
    cases j with
    | inl j => exact sub_eq_zero.mpr (heq j)
    | inr y => exact congrFun haux y

theorem transfer_second_of_auxiliary {l : ℕ}
    {N : ((X ⊕ H) → F) →ₗ[F] ((X ⊕ H) → F)} (ht : S.TransferProperty l N) :
    ∀ Z : Poly K l, S.polyAuxiliary Z.val = 0 → S.polySecond Z.val = N (S.polyFirst Z.val) := by
  intro Z haux
  obtain ⟨W, _, _, hsecond, hunique⟩ := ht (S.polyFirst Z.val)
  simpa only [hunique Z haux rfl] using hsecond

theorem hide_transfer {l : ℕ}
    {N : ((X ⊕ H) → F) →ₗ[F] ((X ⊕ H) → F)} {M : (X → F) →ₗ[F] (X → F)}
    (ht : S.TransferProperty l N)
    (ext : ∀ a : X → F, ∃! b : X ⊕ H → F,
      (∀ i, b (.inl i) = a i) ∧ (∀ j, b (.inr j) = N b (.inr j)))
    (correct : ∀ (a : X → F) (b : X ⊕ H → F), (∀ i, b (.inl i) = a i) →
      (∀ j, b (.inr j) = N b (.inr j)) → ∀ i, N b (.inl i) = M a i) :
    (hideRows S e).TransferProperty l M := by
  intro a
  obtain ⟨b, ⟨hleft, hright⟩, huniqueExtension⟩ := ext a
  obtain ⟨Z, haux, hfirst, hsecond, huniquePoly⟩ := ht b
  refine ⟨Z, (hide_auxiliary S e Z.val).2 ⟨haux, ?_⟩, ?_, ?_, ?_⟩
  · intro j
    rw [hfirst, hsecond]
    exact hright j
  · funext i
    rw [hide_first, hfirst]
    exact hleft i
  · funext i
    rw [hide_second, hsecond]
    exact correct a b hleft hright i
  · intro W hWaux hWfirst
    obtain ⟨hauxW, heqW⟩ := (hide_auxiliary S e W.val).1 hWaux
    apply huniquePoly W hauxW
    refine huniqueExtension _ ⟨?_, ?_⟩
    · intro i
      exact congrFun hWfirst i
    · intro j
      rw [← transfer_second_of_auxiliary S ht W hauxW]
      exact heqW j

end Andreev.Two

#print axioms Andreev.Two.hideRows
#print axioms Andreev.Two.hide_site
#print axioms Andreev.Two.hide_first
#print axioms Andreev.Two.hide_second
#print axioms Andreev.Two.transfer_second_of_auxiliary
#print axioms Andreev.Two.hide_transfer
