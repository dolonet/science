import Grid.SingleSystem

/-! A choice determines exactly one next configuration. Conversely
every allowed output of the listed machine uses such a choice. -/
namespace Grid.SingleTape
open Complexity.CookTableau
open GreedyRun.Control (FiniteCode)
variable {q a r : ℕ}

variable {S Γ A : Type} [FiniteCode S] [FiniteCode Γ] [FiniteCode A]

namespace System
variable (M : System S Γ A)

theorem legal (s : Snapshot S Γ) (c : A) :
    M.listed.toMachine.step s.fin (M.next s c).fin (M.table.symm (s.state,s.tape s.head,c)) := by
  unfold Machine.step
  rw [command]
  refine ⟨rfl,rfl,rfl,rfl,?_,?_⟩
  · simp [Snapshot.fin,next,instruction,GreedyRun.Control.assign]
  · intro j h
    change j ≠ s.head at h
    simp [Snapshot.fin,next,GreedyRun.Control.assign,h]

theorem forced (s : Snapshot S Γ) {d : Config (count S) (count Γ)} {j : M.index}
    (h : M.listed.toMachine.step s.fin d j) :
    ∃ c, d = (M.next s c).fin := by
  unfold Machine.step at h
  rw [entry] at h
  generalize M.table j = y at h
  obtain ⟨u,v,c⟩ := y
  simp only [instruction,Snapshot.fin,Equiv.apply_eq_iff_eq] at h
  obtain ⟨rfl,rfl,hq,hp,hw,ht⟩ := h
  refine ⟨c,?_⟩
  have he : d.tape = (M.next s c).fin.tape := by
    funext j
    by_cases h : j = s.head
    · subst j
      simp only [Snapshot.fin,next,GreedyRun.Control.assign_same]
      exact hw
    · rw [ht j h]; simp [Snapshot.fin,next,GreedyRun.Control.assign,h]
  cases d; simp_all only [Snapshot.fin,next]

theorem accepts_eq (s : Snapshot S Γ) (n : ℕ) :
    Chain M.listed.toMachine n s.fin ↔ M.accepts n s := by
  induction n generalizing s with
  | zero =>
    change code S s.state = code S M.accept ↔ s.state = M.accept
    exact Equiv.apply_eq_iff_eq _
  | succ n ih =>
    rw [Chain,accepts]
    constructor
    · rintro ⟨j,d,h,ht⟩
      obtain ⟨c,rfl⟩ := M.forced s h
      exact ⟨c,(ih _).mp ht⟩
    · rintro ⟨c,h⟩
      exact ⟨_,_,M.legal s c,(ih _).mpr h⟩

def deterministic (D : System S Γ Unit) : TimeCircuit.Deterministic D.listed.toMachine where
  select s c := D.table.symm ((code S).symm s,(code Γ).symm c,())
  source s c := by rw [D.command]; exact Equiv.apply_symm_apply _ _
  reads s c := by rw [D.command]; exact Equiv.apply_symm_apply _ _
  unique s c j h₁ h₂ := by
    apply D.table.injective
    rw [Equiv.apply_symm_apply]
    rw [entry] at h₁ h₂
    exact Prod.ext (((code S).eq_symm_apply).mpr h₁) (Prod.ext (((code Γ).eq_symm_apply).mpr h₂)
      (Subsingleton.elim _ _))

end System
end Grid.SingleTape
