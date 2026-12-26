import Grid.PortFinal

/-! Exact-time acceptance as a chain of local transitions. The
conversion to a tableau uses the same initial tape and time. -/
namespace Grid.SingleTape
open Complexity.CookTableau
open GreedyRun.Control (FiniteCode)
variable {q a r : ℕ}

def Chain (M : Machine q a r) : ℕ → Config q a → Prop
  | 0,c => c.state = M.accept
  | t+1,c => ∃ j d, M.step c d j ∧ Chain M t d

def Track (M : Machine q a r) (t : ℕ) (c : Config q a) :=
  ∃ v : Fin (t+1) → Config q a, ∃ h : Fin t → Fin r,
    v 0 = c ∧ (∀ i, M.step (v i.castSucc) (v i.succ) (h i)) ∧
    (v (Fin.last t)).state = M.accept

theorem chain_iff (M : Machine q a r) (t : ℕ) (c : Config q a) :
    Chain M t c ↔ Track M t c := by
  induction t generalizing c with
  | zero =>
    constructor
    · exact fun h => ⟨fun _ => c,Fin.elim0,rfl,fun i => Fin.elim0 i,h⟩
    · rintro ⟨v,_,he,_,ha⟩
      rw [← he]; exact ha
  | succ t ih =>
    rw [Chain]
    constructor
    · rintro ⟨j,d,hs,hh⟩
      obtain ⟨v,i,he,hl,ha⟩ := (ih d).mp hh
      subst d
      refine ⟨Fin.cases c v,Fin.cases j i,?_,?_,?_⟩
      · simp
      · intro k
        refine Fin.cases ?_ ?_ k
        · simpa only [Fin.castSucc_zero,Fin.cases_zero,Fin.cases_succ] using hs
        · intro z
          simpa only [Fin.succ_castSucc,Fin.cases_succ] using hl z
      · simpa only [← Fin.succ_last,Fin.cases_succ] using ha
    · rintro ⟨v,i,he,hl,ha⟩
      subst c
      refine ⟨i 0,v (Fin.succ 0),hl 0,(ih _).mpr ?_⟩
      exact ⟨fun j => v j.succ,fun j => i j.succ,rfl,fun j => hl j.succ,ha⟩

theorem accepts_iff (M : Machine q a r) (x : List (Fin a)) (t : ℕ) :
    M.acceptsAt x t ↔ Chain M t (M.initial x) := by
  rw [chain_iff]
  constructor
  · rintro ⟨h⟩; exact ⟨_,_,h.start,h.legal,h.accept⟩
  · rintro ⟨v,i,h₁,h₂,h₃⟩; exact ⟨⟨v,i,h₁,h₂,h₃⟩⟩

end Grid.SingleTape
