import Grid.CookTableauReduction

/-! Padding converts acceptance within a time bound to the exact-length
history used by the tableau. -/

namespace Grid.Complexity.CookTableau
open ThreeSAT

def Machine.acceptsWithin (M : Machine q a r) (input : List (Fin a)) (T : ℕ) : Prop :=
  ∃ k ≤ T, M.acceptsAt input k

private theorem extend_once {M : Machine q a r} (h : M.acceptingLoops)
    {input : List (Fin a)} {T : ℕ} (H : History M input T) :
    M.acceptsAt input (T+1) := by
  let c := H.config (Fin.last T)
  obtain ⟨k,hk⟩ := h (c.tape c.head)
  have he : c.state = M.accept := H.accept
  have hstep : M.step c c k := by
    unfold Machine.step
    simp [hk,he,Motion.delta]
  let C : Fin (T+2) → Config q a := Fin.lastCases c H.config
  let K : Fin (T+1) → Fin r := Fin.lastCases k H.choice
  refine ⟨⟨C,K,?_,?_,?_⟩⟩
  · have h0 := Fin.lastCases_castSucc (motive:=fun _ : Fin (T+2) => Config q a) (last:=c) (cast:=H.config) (0 : Fin (T+1))
    simpa [C] using h0.trans H.start
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · change M.step (C (Fin.last T).castSucc) (C (Fin.last T).succ) (K (Fin.last T))
      simpa only [C,K,Fin.succ_last,Fin.lastCases_castSucc,Fin.lastCases_last] using hstep
    · change M.step (C j.castSucc.castSucc) (C j.castSucc.succ) (K j.castSucc)
      simpa only [C,K,Fin.succ_castSucc,Fin.lastCases_castSucc] using H.legal j
  · simpa only [C,Fin.lastCases_last] using he

theorem acceptsWithin_iff_at {M : Machine q a r} (h : M.acceptingLoops)
    (input : List (Fin a)) (T : ℕ) : M.acceptsWithin input T ↔ M.acceptsAt input T := by
  constructor
  · rintro ⟨k,hk,hacc⟩
    exact Nat.le_induction (P := fun t _ => M.acceptsAt input t) hacc
      (fun _ _ high => by obtain ⟨H⟩ := high; exact extend_once h H) T hk
  · exact fun h => ⟨T,le_rfl,h⟩

theorem reduction_within {M : Machine q a r} (h : M.acceptingLoops)
    (input : List (Fin a)) (T : ℕ) :
    Sat (reduction M input T) ↔ M.acceptsWithin input T :=
  (reduction_correct M input T).trans (acceptsWithin_iff_at h input T).symm

/-- A fixed machine and a polynomial deadline. The input alphabet is
embedded by the two symbol addresses of the binary input alphabet. -/
structure BoundedRecognizer (L : List Bool → Prop) (q a r : ℕ) where
  machine : Machine q a r
  encode : Bool → Fin a
  zeroOne : encode false ≠ encode true
  loop : machine.acceptingLoops
  coefficient : ℕ
  degree : ℕ
  recognizes : ∀ x, L x ↔
    machine.acceptsWithin (x.map encode) (coefficient*(x.length+1)^degree)

def BoundedRecognizer.output {L : List Bool → Prop} (R : BoundedRecognizer L q a r)
    (x : List Bool) :=
  reduction R.machine (x.map R.encode) (R.coefficient*(x.length+1)^R.degree)

theorem BoundedRecognizer.cookLevin {L : List Bool → Prop} (R : BoundedRecognizer L q a r)
    (x : List Bool) : Sat (R.output x) ↔ L x :=
  (reduction_within R.loop _ _).trans (R.recognizes x).symm

end Grid.Complexity.CookTableau
