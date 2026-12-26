import Grid.ScanClauses

/-! A path guess updates one cell index and one sign bit. The initial
literal is retained for the endpoint comparison. One counter bounds each
of the two guesses. -/
namespace Grid.Scan
open Finset Succinct Implication
open Isolation (Term)
variable {G : Type} [AddCommGroup G] [DecidableEq G]
variable {X : Finset G} {D : Finset (Term G)}

abbrev Cursor (X : Finset G) := ↥X × Bool

def readLit (u : Cursor X) : Lit G := (u.1.val,u.2)
def other (u : Cursor X) : Cursor X := (u.1,!u.2)

theorem read_inj : Function.Injective (@readLit G X) := by
  rintro ⟨i,p⟩ ⟨j,q⟩ h
  simp [readLit] at h
  exact Prod.ext (Subtype.ext h.1) h.2

def stepOK (r : Frame X D) (f : Family) (u v : Cursor X) :=
  u.1.val ∈ domain r f ∧ v.1.val ∈ domain r f ∧
  someClause r f (fun t => limitedTo (domain r f) t (fun l => l = readLit u ∨ l = readLit (other v)))

theorem step_iff (hc : Clean X D) (r : Frame X D) (f : Family) (u v : Cursor X) :
    stepOK r f u v ↔ edge (domain r f) (constraints r f) (readLit u) (readLit v) := by
  simp only [stepOK,some_clause_iff hc,limited_to]
  rfl


theorem guess_iff (hc : Clean X D) (r : Frame X D) (f : Family)
    (u v : Cursor X) (n : ℕ) :
    Walk (stepOK r f) u n v ↔
      Walk (edge (domain r f) (constraints r f)) (readLit u) n (readLit v) := by
  constructor
  · intro h
    induction h with
    | start => exact .start
    | stay _ ih => exact .stay ih
    | step _ h ih => exact .step ih ((step_iff hc ..).mp h)
  · intro h
    suffices ∀ {w k}, Walk (edge (domain r f) (constraints r f)) (readLit u) k w →
        ∃ v : Cursor X, readLit v = w ∧ Walk (stepOK r f) u k v by
      obtain ⟨b,hb,hb'⟩ := this h
      exact read_inj hb ▸ hb'
    intro w k hw
    induction hw with
    | start => exact ⟨u,rfl,.start⟩
    | stay _ ih =>
      obtain ⟨b,hb,hb'⟩ := ih
      exact ⟨b,hb,.stay hb'⟩
    | @step i a b _ hab ih =>
      obtain ⟨j,hj,hj'⟩ := ih
      let v : Cursor X := (⟨b.1,domain_sub r f hab.2.1⟩,b.2)
      exact ⟨v,rfl,.step hj' ((step_iff hc r f j v).mpr (by rw [hj]; exact hab))⟩

def guess (r : Frame X D) (f : Family) :=
  someClause r f (fun t => limitedTo (domain r f) t (fun _ => False)) ∨
    ∃ u : Cursor X, u.1.val ∈ domain r f ∧
      Walk (stepOK r f) u (2 * (domain r f).card) (other u) ∧
      Walk (stepOK r f) (other u) (2 * (domain r f).card) u


theorem guess_correct (hc : Clean X D) (r : Frame X D) (f : Family) :
    guess r f ↔ Signed.Case.two.refute (domain r f) (constraints r f) := by
  rw [guess,Signed.Case.refute]
  apply or_congr
  · simp [some_clause_iff hc,limited_to,emptyClause,Finset.ext_iff]
  · simp only [guess_iff hc]
    constructor
    · rintro ⟨u,hu,h₁,h₂⟩
      exact ⟨readLit u,hu,h₁,h₂⟩
    · rintro ⟨⟨x,b⟩,hx,h₁,h₂⟩
      exact ⟨(⟨x,domain_sub r f hx⟩,b),hx,h₁,h₂⟩

abbrev PathFrame (X : Finset G) :=
  Cursor X × Cursor X × Cursor X × Fin (2*X.card+1) × Bool

theorem path_bits (X : Finset G) :
    ∃ pack : PathFrame X → Fin (2 ^ (5 * ((2*X.card+2).size))), Function.Injective pack := by
  apply inject_into id Function.injective_id
  rw [mul_comm 5 _,pow_mul]
  have h := (Nat.lt_size_self (2*X.card+2)).le
  simp only [PathFrame,Cursor,Fintype.card_prod,Fintype.card_fin,Fintype.card_coe,Fintype.card_bool]
  have h₁ : X.card * 2 ≤ 2 ^ (2*X.card+2).size := by omega
  have h₂ : 2*X.card+1 ≤ 2 ^ (2*X.card+2).size := by omega
  have h₃ : 2 ≤ 2 ^ (2*X.card+2).size := by omega
  exact (Nat.mul_le_mul h₁ (Nat.mul_le_mul h₁
    (Nat.mul_le_mul h₁ (Nat.mul_le_mul h₂ h₃)))).trans (le_of_eq (by ring))

end Grid.Scan
