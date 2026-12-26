import Grid.CookTableauPadding

/-! Add stationary transitions at acceptance. The first accepting prefix
of a computation uses only the original instructions. -/

namespace Grid.Complexity.CookTableau
open ThreeSAT

def Machine.padded (M : Machine q a r) : Machine q a (r+a) :=
  ⟨M.start,M.accept,M.blank,Fin.addCases M.commands
    (fun c => ⟨M.accept,c,M.accept,c,.stay⟩)⟩

theorem Machine.padded_loops (M : Machine q a r) : M.padded.acceptingLoops := by
  intro c
  exact ⟨Fin.natAdd r c,by simp [Machine.padded]⟩

theorem Machine.padded_within (M : Machine q a r) (input : List (Fin a)) (T : ℕ) :
    M.padded.acceptsWithin input T ↔ M.acceptsWithin input T := by
  constructor
  · rintro ⟨l,hl,⟨H⟩⟩
    classical
    let P := fun i : ℕ => ∃ h : i ≤ l, (H.config ⟨i,by omega⟩).state = M.accept
    have hex : ∃ i, P i := ⟨l,le_rfl,H.accept⟩
    let k := Nat.find hex
    obtain ⟨hkl,hacc⟩ := Nat.find_spec hex
    change k ≤ l at hkl
    let C : Fin (k+1) → Config q a := fun i => H.config (Fin.castLE (by omega) i)
    have h (i : Fin k) : ∃ z, M.step (C i.castSucc) (C i.succ) z := by
      let j : Fin l := Fin.castLE hkl i
      have hh := H.legal j
      let u := (finSumFinEquiv : Fin r ⊕ Fin a ≃ Fin (r+a)).symm (H.choice j)
      have hu : finSumFinEquiv u = H.choice j := Equiv.apply_symm_apply _ _
      cases hu' : u with
      | inl z =>
        rw [hu',finSumFinEquiv_apply_left] at hu
        have he : M.padded.commands (H.choice j) = M.commands z := by
          rw [← hu]
          simp only [Machine.padded,Fin.addCases_left]
        refine ⟨z,?_⟩
        unfold Machine.step at hh ⊢
        rw [he] at hh
        exact hh
      | inr c =>
        rw [hu',finSumFinEquiv_apply_right] at hu
        have he : M.padded.commands (H.choice j) = ⟨M.accept,c,M.accept,c,.stay⟩ := by
          rw [← hu]
          simp only [Machine.padded,Fin.addCases_right]
        have hs := hh.1
        change (H.config j.castSucc).state = (M.padded.commands (H.choice j)).source at hs
        rw [he] at hs
        have hwrong : P i.val := ⟨by omega,hs⟩
        exact False.elim (Nat.find_min hex i.isLt hwrong)
    exact ⟨k,hkl.trans hl,⟨⟨C,fun i => (h i).choose,H.start,
      fun i => (h i).choose_spec,hacc⟩⟩⟩
  · rintro ⟨k,hk,⟨H⟩⟩
    refine ⟨k,hk,⟨⟨H.config,fun i => Fin.castAdd a (H.choice i),H.start,?_,H.accept⟩⟩⟩
    intro i
    unfold Machine.step
    have hc : M.padded.commands (Fin.castAdd a (H.choice i)) = M.commands (H.choice i) := by
      simp only [Machine.padded,Fin.addCases_left]
    rw [hc]
    exact H.legal i

/-- The reduction accepts an unnormalized machine directly. Padding is an
explicit addition of one instruction per tape symbol. -/
def reduceBounded (M : Machine q a r) (input : List (Fin a)) (T : ℕ) :=
  reduction M.padded input T

theorem reduceBounded_correct (M : Machine q a r) (input : List (Fin a)) (T : ℕ) :
    Sat (reduceBounded M input T) ↔ M.acceptsWithin input T :=
  (reduction_within M.padded_loops input T).trans (M.padded_within input T)

/-- A fixed machine with a polynomial deadline yields a width-three
formula for each binary input. -/
theorem cookLevin_of_polynomial_time (M : Machine q a r) (encode : Bool → Fin a)
    (coefficient degree : ℕ) (L : List Bool → Prop)
    (recognizes : ∀ x, L x ↔ M.acceptsWithin (x.map encode) (coefficient*(x.length+1)^degree))
    (x : List Bool) :
    Sat (reduceBounded M (x.map encode) (coefficient*(x.length+1)^degree)) ↔ L x :=
  (reduceBounded_correct M _ _).trans (recognizes x).symm

end Grid.Complexity.CookTableau
