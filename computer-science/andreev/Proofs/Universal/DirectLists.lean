import LocalLists

namespace Andreev.Two

open DG29.TraceControls

variable {F K X Y D R : Type} [Field F] [Field K] [Algebra F K] {T : Finset K}

/-- First readings identify the passing polynomials with the locally admissible inputs. -/
theorem direct_local (S : RowSystem F K X Y D R T) (P : X → F → F → Prop)
    {l : ℕ} {M : (X → F) →ₗ[F] (X → F)} (ht : S.TransferProperty l M) :
    ∃ e : {Z : Poly K l // ∀ r ∈ T, Z.val.eval r ∈ localLists S id P r} ≃
        {v : X → F // ∀ a, P a (v a) (M v a)},
      (∀ Z, (e Z).val = S.polyFirst Z.val.val) ∧
      (∀ Z, S.polySecond Z.val.val = M (e Z).val) := by
  classical
  let Passing := {Z : Poly K l // ∀ r ∈ T, Z.val.eval r ∈ localLists S id P r}
  let Admissible := {v : X → F // ∀ a, P a (v a) (M v a)}
  have pass (Z : Poly K l) :
      (∀ r ∈ T, Z.val.eval r ∈ localLists S id P r) ↔
        (∀ a, P a (S.polyFirst Z.val a) (S.polySecond Z.val a)) ∧
          S.polyAuxiliary Z.val = 0 := by
    exact (pass_local S id P Z.val.eval).trans
      (and_congr Iff.rfl ⟨fun h => funext h, fun h y => congrFun h y⟩)
  have aux (Z : Passing) : S.polyAuxiliary Z.val.val = 0 :=
    ((pass Z.val).mp Z.property).2
  have second (Z : Passing) : S.polySecond Z.val.val = M (S.polyFirst Z.val.val) := by
    obtain ⟨W, _, _, hsecond, hunique⟩ := ht (S.polyFirst Z.val.val)
    have hZW := hunique Z.val (aux Z) rfl
    calc
      S.polySecond Z.val.val = S.polySecond W.val :=
        congrArg (fun U : Poly K l => S.polySecond U.val) hZW
      _ = M (S.polyFirst Z.val.val) := hsecond
  let read : Passing → Admissible := fun Z =>
    ⟨S.polyFirst Z.val.val, second Z ▸ ((pass Z.val).mp Z.property).1⟩
  have hinj : Function.Injective read := by
    intro Z W h
    have hfirst : S.polyFirst W.val.val = S.polyFirst Z.val.val :=
      (congrArg Subtype.val h).symm
    obtain ⟨V, _, _, _, hunique⟩ := ht (S.polyFirst Z.val.val)
    exact Subtype.ext ((hunique Z.val (aux Z) rfl).trans (hunique W.val (aux W) hfirst).symm)
  have hsurj : Function.Surjective read := by
    intro v
    obtain ⟨Z, haux, hfirst, hsecond, _⟩ := ht v.val
    have hpass : ∀ a, P a (S.polyFirst Z.val a) (S.polySecond Z.val a) := by
      rw [hfirst, hsecond]
      exact v.property
    exact ⟨⟨Z, (pass Z).mpr ⟨hpass, haux⟩⟩, Subtype.ext hfirst⟩
  exact ⟨Equiv.ofBijective read ⟨hinj, hsurj⟩, fun _ => rfl, second⟩

#print axioms Andreev.Two.direct_local

end Andreev.Two
